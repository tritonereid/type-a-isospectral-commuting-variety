import Proof.V19CovPoly
/-!
# Symmetric inputs before restriction

The quotient presentation of a symmetric power gives the invariant columns
of a multilinear map. Restriction to diagonal pairs intertwines the actual
input permutations of the tensor covariants.
-/
noncomputable section
namespace IsoComm.V19
open Chart.Row Coloring Diag Cov Equiv MvPolynomial Matrix
variable {n m : ℕ}

def wordPerm (n : ℕ) (σ : Perm (Fin m)) : Equiv.Perm (Word n m) :=
  ⟨fun s => s ∘ σ,fun s => s ∘ σ.symm,fun s => by funext i; simp,fun s => by funext i; simp⟩

section
variable {N : Type} [CommRing N] [Algebra ℂ N] {ρ : Action n ℂ N}

omit [Algebra ℂ N] in
lemma power_perm (g : Mat n N) (σ : Perm (Fin m)) (r s : Word n m) :
    power g m (r ∘ σ) (s ∘ σ) = power g m r s :=
  Equiv.prod_comp σ (fun i => g (r i) (s i))

def permIn (σ : Perm (Fin m)) (T : space ρ m) : space ρ m :=
  ⟨Matrix.of (fun r s => T.val r (s ∘ σ)),by
    intro g
    refine Matrix.ext fun r s => ?_
    have he := congrFun (congrFun (T.property g) r) (s ∘ σ)
    refine he.trans ?_
    rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp (wordPerm n σ)]
    exact Finset.sum_congr rfl fun t _ => by
      change T.val r (t ∘ σ) * power _ _ (t ∘ σ) (s ∘ σ) = _
      rw [power_perm]; rfl⟩

end

lemma diag_permIn (σ : Perm (Fin m)) (T : TensorCov n m) :
    V19.diag n m (permIn σ T) = permAct σ (V19.diag n m T) := by
  apply rep_unique (diag_rep _)
  intro r s p
  exact diag_rep T r (s ∘ σ) p

local instance srcAlg (n : ℕ) : Algebra ℂ (Norm n) := (Norm n).algebra'
local instance srcMod (n : ℕ) : Module ℂ (Norm n) := Algebra.toModule

def SymSource (n m : ℕ) : Submodule ℂ (TensorCov n m) where
  carrier := {T | ∀ (σ : Perm (Fin m)) (r s : Word n m), T.val r (s ∘ σ) = T.val r s}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun {_ _} h k σ r s => congrArg₂ (· + ·) (h σ r s) (k σ r s)
  smul_mem' := fun c {_} h σ r s => congrArg (c • ·) (h σ r s)

lemma symmetric_iff (T : TensorCov n m) :
    T ∈ SymSource n m ↔ V19.diag n m T ∈ symCov n m := by
  rw [mem_symCov,and_iff_right (mem_cov.mpr ⟨T,rfl⟩)]
  constructor
  · intro h σ
    rw [← diag_permIn]
    exact congrArg _ (Subtype.ext (Matrix.ext (h σ)))
  · intro h σ r s
    have e : permIn σ T = T := diag_injective _ _ ((diag_permIn σ T).trans (h σ))
    exact congrArg (fun X : TensorCov n m => X.val r s) e

def tensorEquiv (n m : ℕ) : TensorCov n m ≃ₗ[ℂ] cov n m :=
  LinearEquiv.ofBijective
    ((V19.diag n m).codRestrict ((cov n m).restrictScalars ℂ) (fun T => mem_cov.mpr ⟨T,rfl⟩))
    (covEquiv_bijective n m)

def symModel (n m : ℕ) : SymSource n m ≃ₗ[ℂ] symCov n m :=
  LinearEquiv.ofBijective
    (((V19.diag n m).comp (SymSource n m).subtype).codRestrict
      ((symCov n m).restrictScalars ℂ) fun T => (symmetric_iff T.val).mp T.property)
    ⟨fun _ _ h => Subtype.ext (diag_injective _ _ (congrArg Subtype.val h)),by
      rintro ⟨F,hF⟩
      obtain ⟨T,rfl⟩ := mem_cov.mp (mem_symCov.mp hF).1
      exact ⟨⟨_,(symmetric_iff T).mpr hF⟩,rfl⟩⟩

lemma symModel_apply (T : SymSource n m) : (symModel n m T).val = V19.diag n m T.val := rfl

def generated.symmetricCoordinate (hg : generated n m) :
    SymSource n m ≃ₗ[ℂ] Polygraph.Coordinate n m :=
  (symModel n m).trans ((hg.symEquiv.restrictScalars ℂ).trans
    (Polygraph.coordinateLin n m).symm)

lemma generated.coordinate_apply (hg : generated n m) (T : SymSource n m) (r : Word n m) :
    (Polygraph.coordinateLin n m (hg.symmetricCoordinate T)).val r =
      ∑ s, V19.diag n m T.val r s := by
  rw [generated.symmetricCoordinate,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]; rfl

end IsoComm.V19
