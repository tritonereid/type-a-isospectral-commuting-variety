import Proof.V23KoszulFlat
import Mathlib.RingTheory.IsTensorProduct

/-!
# Relative exactness of a specialized resolution

Let an R-module A give the new scalars S by extension to D. The new
termwise extensions are then tensor products with A over R. The actual
specialized differentials are intertwined by the canonical equivalences.
-/

noncomputable section
namespace IsoComm.V23.Koszul

open scoped TensorProduct
set_option maxHeartbeats 450000

variable {R D S A : Type} [CommRing R] [CommRing D] [CommRing S] [Algebra R D]
  [Algebra D S] [Algebra R S] [IsScalarTower R D S]
  [AddCommGroup A] [Module R A] {u : A →ₗ[R] S} (hu : IsBaseChange D u)
  {M P : Type} [AddCommGroup M] [Module R M] [Module D M] [IsScalarTower R D M]
  [AddCommGroup P] [Module R P] [Module D P] [IsScalarTower R D P]
  {N Q : Type} [AddCommGroup N] [Module D N] [Module S N] [IsScalarTower D S N]
  [AddCommGroup Q] [Module D Q] [Module S Q] [IsScalarTower D S Q]
  {f : M →ₗ[D] N} (hf : IsBaseChange S f) {g : P →ₗ[D] Q} (hg : IsBaseChange S g)

def relativeEquiv : M ⊗[R] A ≃ₗ[D] N :=
  (hu.tensorEquiv M).symm.trans ((TensorProduct.comm D M S).trans (hf.equiv.restrictScalars D))

lemma relativeEquiv_tmul (m : M) (a : A) : relativeEquiv hu hf (m ⊗ₜ[R] a) = u a • f m := by
  have h : hu.tensorEquiv M (m ⊗ₜ[D] u a) = m ⊗ₜ[R] a := by
    simp [IsBaseChange.tensorEquiv,IsBaseChange.equiv_symm_apply]
  rw [← h]
  simp [relativeEquiv, IsBaseChange.equiv_tmul]

lemma relative_natural (d : M →ₗ[D] P) (d' : N →ₗ[S] Q)
    (h : ∀ m, g (d m) = d' (f m)) (x : M ⊗[R] A) :
    d' (relativeEquiv hu hf x) =
      relativeEquiv hu hg ((d.restrictScalars R).rTensor A x) := by
  induction x with
  | tmul m a => rw [relativeEquiv_tmul,map_smul,LinearMap.rTensor_tmul,
      LinearMap.restrictScalars_apply,relativeEquiv_tmul,h]
  | add x y hx hy => simp only [map_add,hx,hy]

variable (K L : ℕ → Type)
  [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)] [∀ i, Module D (K i)]
  [∀ i, IsScalarTower R D (K i)]
  [∀ i, AddCommGroup (L i)] [∀ i, Module D (L i)] [∀ i, Module S (L i)]
  [∀ i, IsScalarTower D S (L i)]
  (d : ∀ i, K (i+1) →ₗ[D] K i) (d' : ∀ i, L (i+1) →ₗ[S] L i)
  (j : ∀ i, K i →ₗ[D] L i) (hj : ∀ i, IsBaseChange S (j i))
  (hd : ∀ i x, j i (d i x) = d' i (j (i+1) x))

include hu hj hd in
theorem relative_exact [Module.Flat R P] (v : K 0 →ₗ[D] P)
    (hflat : ∀ i, Module.Flat R (K i))
    (he : ∀ i, Function.Exact (d (i+1)) (d i))
    (h₀ : Function.Exact (d 0) v) (hv : Function.Surjective v) (q : ℕ) :
    Function.Exact (d' (q+1)) (d' q) := by
  let e (i : ℕ) := relativeEquiv hu (hj i)
  have heq i x : d' i (e (i+1) x) =
      e i (((d i).restrictScalars R).rTensor A x) :=
    relative_natural hu _ _ _ _ (hd i) x
  have ht := tensor_chain A K (fun i => (d i).restrictScalars R)
    (v.restrictScalars R) hflat he h₀ hv q
  intro y
  obtain ⟨x,rfl⟩ := (e (q+1)).surjective y
  rw [heq,map_eq_zero_iff _ (e q).injective,ht x]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨e (q+2) z,heq (q+1) z⟩
  · rintro ⟨z,hz⟩
    obtain ⟨t,rfl⟩ := (e (q+2)).surjective z
    rw [heq] at hz
    exact ⟨t,(e (q+1)).injective hz⟩

end IsoComm.V23.Koszul
