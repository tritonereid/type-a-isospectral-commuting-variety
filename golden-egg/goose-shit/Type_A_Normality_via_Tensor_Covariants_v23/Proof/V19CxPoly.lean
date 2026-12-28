import Proof.V19CxTotal

/-!
# The reduced polygraph at each face and its restriction maps
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

def graphIdeal (n : ℕ) (D : Finset (Fin m)) : Ideal (TestPoly n m) where
  carrier := {f | ∀ c : Labels n m, Valid D c → ev c f = 0}
  zero_mem' := by intro c _; simp
  add_mem' := by
    intro f g hf hg c hc
    rw [map_add, hf c hc, hg c hc, add_zero]
  smul_mem' := by
    intro f g hg c hc
    rw [smul_eq_mul,map_mul,hg c hc,mul_zero]

lemma mem_graphIdeal {f : TestPoly n m} :
    f ∈ graphIdeal n D ↔ ∀ c : Labels n m, Valid D c → ev c f = 0 := Iff.rfl

lemma graphIdeal_mono (n : ℕ) (h : D ⊆ E) : graphIdeal n D ≤ graphIdeal n E := by
  intro f hf c hc
  have hh := mem_graphIdeal.mp hf _ (hc.truncate h)
  rw [← hc.merge_truncate h,← ev_ev,hh,map_zero]

abbrev PolyFace (n : ℕ) (D : Finset (Fin m)) := TestPoly n m ⧸ graphIdeal n D

abbrev polyPack (n : ℕ) (D : Finset (Fin m)) : TestPoly n m →ₗ[TestPoly n m] PolyFace n D :=
  (graphIdeal n D).mkQ

def polyMap (n : ℕ) (h : D ⊆ E) : PolyFace n D →ₗ[TestPoly n m] PolyFace n E :=
  (graphIdeal n D).mapQ (graphIdeal n E) LinearMap.id (graphIdeal_mono n h)

@[simp] lemma polyMap_pack (h : D ⊆ E) (f : TestPoly n m) :
    polyMap n h (polyPack n D f) = polyPack n E f := rfl

lemma polyPack_surjective (n : ℕ) (D : Finset (Fin m)) : Function.Surjective (polyPack n D) :=
  (graphIdeal n D).mkQ_surjective

lemma polyPack_eq_zero {f : TestPoly n m} :
    polyPack n D f = 0 ↔ f ∈ graphIdeal n D := Submodule.Quotient.mk_eq_zero _

lemma polyMap_surjective (n : ℕ) (h : D ⊆ E) : Function.Surjective (polyMap n h) := by
  intro x
  obtain ⟨f,rfl⟩ := polyPack_surjective _ _ x
  exact ⟨polyPack n D f,rfl⟩

def polyCube (n m : ℕ) : Cube (TestPoly n m) m where
  obj := PolyFace n
  map := fun h => polyMap n h
  refl := by
    intro D x
    obtain ⟨f,rfl⟩ := polyPack_surjective _ _ x
    rfl
  trans := by
    intro D E J h h' x
    obtain ⟨f,rfl⟩ := polyPack_surjective _ _ x
    rfl

abbrev polyTerm (n m d : ℕ) := (polyCube n m).Term d

end IsoComm.V19.Cx
