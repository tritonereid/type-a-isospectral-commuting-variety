import Proof.V19CxMaps
import Proof.V19CxPoly

/-!
# Input invariants and restriction to the reduced polygraphs

Summing over the input labels is diagonal evaluation on the multilinear
inputs and sends each free basis vector to one. Its inverse on the fixed
part is normalized averaging. Both operations are defined on every face
and intertwine all restriction maps.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

def weigh (n m : ℕ) : TestPoly n m := C ((Fintype.card (Orderings m) : ℂ)⁻¹)

lemma weigh_mul (n m : ℕ) :
    weigh n m * (Fintype.card (Orderings m) : TestPoly n m) = 1 := by
  have h : (Fintype.card (Orderings m) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  rw [weigh,← map_natCast (C (R := ℂ)),← map_mul,inv_mul_cancel₀ h,map_one]

def mass (n m : ℕ) : Raw n m →ₗ[TestPoly n m] TestPoly n m :=
  ∑ σ : Orderings m, LinearMap.proj σ

lemma mass_apply (F : Raw n m) : mass n m F = ∑ σ, F σ := by
  simp [mass,LinearMap.sum_apply]

lemma ev_mass (c : Labels n m) (F : Raw n m) :
    ev c (mass n m F) = ∑ t : Labels n m, entry c t F := by
  rw [mass_apply,map_sum]
  simp only [entry]
  rw [Finset.sum_comm]
  simp

def rowSum (n : ℕ) (D : Finset (Fin m)) : Face n D →ₗ[TestPoly n m] PolyFace n D :=
  (rel n D).mapQ (graphIdeal n D) (mass n m) (by
    intro F hF c hc
    rw [ev_mass]
    exact Finset.sum_eq_zero fun t _ => mem_rel.mp hF _ hc t)

@[simp] lemma rowSum_pack (F : Raw n m) :
    rowSum n D (pack n D F) = polyPack n D (mass n m F) := rfl

def spread (n m : ℕ) : TestPoly n m →ₗ[TestPoly n m] Raw n m where
  toFun f _ := weigh n m * f
  map_add' f g := by funext σ; simp [mul_add]
  map_smul' f g := by funext σ; simp [mul_left_comm]

lemma spread_apply (f : TestPoly n m) (σ : Orderings m) :
    spread n m f σ = weigh n m * f := rfl

def average (n : ℕ) (D : Finset (Fin m)) : PolyFace n D →ₗ[TestPoly n m] Face n D :=
  (graphIdeal n D).mapQ (rel n D) (spread n m) (by
    intro f hf c hc t
    simp [entry,spread_apply,mem_graphIdeal.mp hf c hc])

@[simp] lemma average_pack (f : TestPoly n m) :
    average n D (polyPack n D f) = pack n D (spread n m f) := rfl

lemma mass_spread (f : TestPoly n m) : mass n m (spread n m f) = f := by
  rw [mass_apply]
  simp only [spread_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
  rw [mul_comm _ (weigh n m),weigh_mul,one_mul]

lemma spread_mass (F : Raw n m) :
    spread n m (mass n m F) = weigh n m • ∑ τ, rawS n τ F := by
  funext σ
  rw [spread_apply,mass_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
  congr 1
  exact (Equiv.sum_comp (Equiv.mulLeft σ) F).symm

@[simp] lemma rowSum_average (x : PolyFace n D) : rowSum n D (average n D x) = x := by
  obtain ⟨f,rfl⟩ := polyPack_surjective _ _ x
  rw [average_pack,rowSum_pack,mass_spread]

lemma average_rowSum (x : Face n D) :
    average n D (rowSum n D x) = weigh n m • ∑ τ, actS n D τ x := by
  obtain ⟨F,rfl⟩ := pack_surjective _ _ x
  simp only [rowSum_pack,average_pack,spread_mass,map_sum,map_smul,actS_pack]

@[simp] lemma actS_average (τ : Orderings m) (x : PolyFace n D) :
    actS n D τ (average n D x) = average n D x := by
  obtain ⟨f,rfl⟩ := polyPack_surjective _ _ x
  rfl

@[simp] lemma rowSum_actS (τ : Orderings m) (x : Face n D) :
    rowSum n D (actS n D τ x) = rowSum n D x := by
  obtain ⟨F,rfl⟩ := pack_surjective _ _ x
  rw [actS_pack,rowSum_pack,rowSum_pack,mass_apply,mass_apply]
  exact congrArg (polyPack n D) (Equiv.sum_comp (Equiv.mulRight τ) F)

lemma average_rowSum_fixed (x : Face n D) (h : ∀ τ, actS n D τ x = x) :
    average n D (rowSum n D x) = x := by
  rw [average_rowSum]
  simp only [h,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul (TestPoly n m), smul_smul, weigh_mul, one_smul]

def toPoly (n m : ℕ) : (covCube n m).Hom (polyCube n m) where
  app D := rowSum n D
  natural := by
    intro D E h x
    obtain ⟨F,rfl⟩ := pack_surjective n D x
    rfl

def fromPoly (n m : ℕ) : (polyCube n m).Hom (covCube n m) where
  app D := average n D
  natural := by
    intro D E h x
    obtain ⟨f,rfl⟩ := polyPack_surjective n D x
    rfl

lemma toPoly_fromPoly (a : ℕ) (x : polyTerm n m a) :
    (toPoly n m).degree a ((fromPoly n m).degree a x) = x := by
  funext D
  exact rowSum_average (x D)

lemma fromPoly_toPoly (a : ℕ) (x : term n m a) :
    (fromPoly n m).degree a ((toPoly n m).degree a x) = weigh n m • ∑ τ, termS n a τ x := by
  funext D
  rw [Pi.smul_apply,Finset.sum_apply]
  exact average_rowSum (x D)

lemma termS_fromPoly (a : ℕ) (τ : Orderings m) (x : polyTerm n m a) :
    termS n a τ ((fromPoly n m).degree a x) = (fromPoly n m).degree a x := by
  funext D
  exact actS_average τ (x D)

lemma toPoly_termS (a : ℕ) (τ : Orderings m) (x : term n m a) :
    (toPoly n m).degree a (termS n a τ x) = (toPoly n m).degree a x := by
  funext D
  exact rowSum_actS τ (x D)

def fixedFace (n : ℕ) (D : Finset (Fin m)) : Submodule (TestPoly n m) (Face n D) where
  carrier := {x | ∀ τ, actS n D τ x = x}
  zero_mem' τ := map_zero _
  add_mem' := by intro x y hx hy τ; rw [map_add,hx τ,hy τ]
  smul_mem' := by intro f x hx τ; rw [map_smul,hx τ]

lemma mem_fixedFace {x : Face n D} : x ∈ fixedFace n D ↔ ∀ τ, actS n D τ x = x := Iff.rfl

def fixedEquiv (n : ℕ) (D : Finset (Fin m)) : fixedFace n D ≃ₗ[TestPoly n m] PolyFace n D where
  toFun x := rowSum n D x.val
  invFun x := ⟨average n D x,fun τ => actS_average τ x⟩
  map_add' x y := map_add (rowSum n D) x.val y.val
  map_smul' f x := map_smul (rowSum n D) f x.val
  left_inv x := Subtype.ext (average_rowSum_fixed x.val x.property)
  right_inv x := rowSum_average x

def fixedMap (n : ℕ) (h : D ⊆ E) :
    fixedFace n D →ₗ[TestPoly n m] fixedFace n E :=
  (faceMap n h).restrict (by
    intro x hx τ
    rw [← faceMap_actS,mem_fixedFace.mp hx])

def fixedCube (n m : ℕ) : Cube (TestPoly n m) m where
  obj D := fixedFace n D
  map := fun h => fixedMap n h
  refl := by intro D x; exact Subtype.ext (faceMap_self x.val)
  trans := by intro D E J h h' x; exact Subtype.ext (faceMap_faceMap h h' x.val)

def fixedToPoly (n m : ℕ) : (fixedCube n m).Hom (polyCube n m) where
  app D := (fixedEquiv n D).toLinearMap
  natural := by intro D E h x; exact (toPoly n m).natural h x.val

def polyToFixed (n m : ℕ) : (polyCube n m).Hom (fixedCube n m) where
  app D := (fixedEquiv n D).symm.toLinearMap
  natural := by intro D E h x; exact Subtype.ext ((fromPoly n m).natural h x)

open CategoryTheory

/-- The invariant version of the evaluation complex is literally
isomorphic, as a cochain complex, to the alternating polygraph complex. -/
def invariantPolyIso (n m : ℕ) : (fixedCube n m).complex ≅ (polyCube n m).complex where
  hom := (fixedToPoly n m).map
  inv := (polyToFixed n m).map
  hom_inv_id := by
    apply HomologicalComplex.hom_ext
    intro a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (polyToFixed n m).degree a ((fixedToPoly n m).degree a x) = x
    funext D
    exact (fixedEquiv n D.val).symm_apply_apply (x D)
  inv_hom_id := by
    apply HomologicalComplex.hom_ext
    intro a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (fixedToPoly n m).degree a ((polyToFixed n m).degree a x) = x
    funext D
    exact (fixedEquiv n D.val).apply_symm_apply (x D)

end IsoComm.V19.Cx
