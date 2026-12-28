import Proof.V23KoszulAcyclic
import Proof.V23KoszulOperators

/-!
# Polynomial differences kill Koszul homology

A polynomial on affine space has two actions on the dual tensor product.
Their difference is zero up to a boundary. For invariant polynomials the
actions are scalars, giving precisely the support condition needed for
the depth test.
-/

noncomputable section
namespace IsoComm.V23.Koszul
open scoped TensorProduct
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Coefficients
variable {D ι M : Type} [CommRing D] [AddCommGroup M] [Module D M] {q : ℕ}

lemma post_add (u v : Module.End D M) (z : Form D ι M q) :
    post q (u + v) z = post q u z + post q v z := rfl

lemma post_sub (u v : Module.End D M) (z : Form D ι M q) :
    post q (u - v) z = post q u z - post q v z := rfl

lemma post_mul (u v : Module.End D M) (z : Form D ι M q) :
    post q (u * v) z = post q u (post q v z) := rfl

lemma post_scalar (a : D) (z : Form D ι M q) :
    post q (algebraMap D (Module.End D M) a) z = a • z := rfl

variable [Fintype ι] [DecidableEq ι]

lemma post_boundary (δ : ι → Module.End D M) (u : Module.End D M)
    (hu : ∀ i, Commute u (δ i)) {z : Form D ι M q} (hz : z ∈ LinearMap.range (diff δ q)) :
    post q u z ∈ LinearMap.range (diff δ q) := by
  obtain ⟨v,rfl⟩ := hz
  exact ⟨post _ u v,diff_post δ u hu v⟩

end Coefficients

variable (D : Type) [CommRing D] {k ι P Q : Type} [CommRing k] [Algebra k D]
  [Fintype ι] [DecidableEq ι]
  [CommRing P] [Algebra D P] [Algebra k P] [IsScalarTower k D P]
  [CommRing Q] [Algebra D Q] [Algebra k Q] [IsScalarTower k D Q]
  (X : MvPolynomial ι k →ₐ[k] P) (Y : MvPolynomial ι k →ₐ[k] Q)

lemma polynomial_boundary {q : ℕ} (z : Form D ι (Coeff D P Q) (q+1))
    (hz : diff (delta D X Y) q z = 0) (p : MvPolynomial ι k) :
    post (q+1) (left D P Q (X p)) z - post (q+1) (right D P Q (Y p)) z ∈
      LinearMap.range (diff (delta D X Y) (q+1)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq,AlgHom.commutes,AlgHom.commutes,
      IsScalarTower.algebraMap_apply k D P,IsScalarTower.algebraMap_apply k D Q,
      AlgHom.commutes,AlgHom.commutes,sub_self]
    exact Submodule.zero_mem _
  | add p r hp hr =>
    rw [map_add,map_add,map_add,map_add,post_add,post_add,add_sub_add_comm]
    exact Submodule.add_mem _ hp hr
  | mul_X p i hp =>
    have hi := coordinate_boundary (delta D X Y) i hz
    unfold delta at hi
    rw [post_sub] at hi
    have h₁ := post_boundary _ _ (commute_left D X Y (X p)) hi
    have h₂ := post_boundary _ _ (commute_right D X Y (Y (MvPolynomial.X i))) hp
    rw [map_sub,← post_mul,← post_mul] at h₁ h₂
    rw [(commute_lr D (X p) (Y (MvPolynomial.X i))).eq] at h₁
    rw [map_mul,map_mul,map_mul,map_mul,
      ((Commute.all (Y p) (Y (MvPolynomial.X i))).map (right D P Q)).eq]
    simpa only [sub_add_sub_cancel] using Submodule.add_mem _ h₁ h₂

variable {S : Type} (r : S → MvPolynomial ι k) (a b : S → D)
    (ha : ∀ s, X (r s) = algebraMap D P (a s))
    (hb : ∀ s, Y (r s) = algebraMap D Q (b s))

include ha hb in
theorem polynomial_ann :
    Ideal.span (Set.range (fun s => a s - b s)) ≤ annPositive (delta D X Y) := by
  rw [Ideal.span_le]
  rintro _ ⟨s,rfl⟩ q z hz
  have h := polynomial_boundary D X Y z hz (r s)
  rw [ha,hb,AlgHom.commutes,AlgHom.commutes,post_scalar,post_scalar,← sub_smul] at h
  exact h

variable [IsNoetherianRing D] [Module.Finite D P] [Module.Projective D P]
  [Module.Finite D Q] [Module.Projective D Q]

include ha hb in
theorem polynomial_exact
    (hdepth : (Fintype.card ι : ℕ∞) ≤
      (Ideal.span (Set.range (fun s => a s - b s))).depth (ModuleCat.of D D)) (q : ℕ) :
    Function.Exact (diff (delta D X Y) (q+1)) (diff (delta D X Y) q) :=
  positive_exact _ (delta_commute D X Y) _
    ((polynomial_ann D X Y r a b ha hb).trans Ideal.le_radical) hdepth q

end IsoComm.V23.Koszul
