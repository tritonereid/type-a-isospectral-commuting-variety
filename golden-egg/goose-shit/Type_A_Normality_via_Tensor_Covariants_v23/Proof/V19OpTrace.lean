import Proof.V19Separate

/-!
# Trace coordinates and separation of the regular operators

A polynomial separability element gives both a reconstruction formula
for the entire algebra and coefficient extraction in the skew group ring.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Cx Coloring Equiv
open scoped Classical

variable {n m : ℕ} {S : Finset (Fin (count n m))}

namespace Splitter
variable (s : Splitter n m)

abbrev left (j : s.ι) : K n m := embed n m (s.a j)
abbrev right (j : s.ι) : K n m := embed n m (s.b j)
abbrev norm : K n m := embed n m s.D

theorem norm_ne : s.norm ≠ 0 := by
  rw [norm, Ne, embed_zero]
  exact s.ne

theorem formula' (σ : Orderings m) :
    ∑ j, s.left j * perm n σ (s.right j) = if σ = 1 then s.norm else 0 := by
  simpa only [left,right,norm,perm_embed,map_sum,map_mul,apply_ite (embed n m),map_zero]
    using congrArg (embed n m) (s.formula σ)

theorem shifted (σ τ : Orderings m) :
    ∑ j, s.left j * perm n τ (perm n σ⁻¹ (s.right j)) =
      if τ = σ then s.norm else 0 := by
  simp only [← perm_mul,s.formula',mul_inv_eq_one]

theorem expansion (x : K n m) :
    ∑ j, orbitSum (s.right j*x) * s.left j = s.norm*x := by
  simp only [orbitSum,Finset.sum_mul,map_mul]
  rw [Finset.sum_comm]
  have h (σ : Orderings m) :
      ∑ j, perm n σ (s.right j) * perm n σ x * s.left j =
        (if σ = 1 then s.norm else 0) * perm n σ x := by
    rw [← s.formula',Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm _ (s.left _),mul_assoc]
  simp only [h,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,perm_one]

theorem coefficient (F : Op n m) (σ : Orderings m) :
    ∑ j, s.left j * applyOp F (perm n σ⁻¹ (s.right j)) = s.norm * F σ := by
  simp only [applyOp,Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (τ : Orderings m) :
      ∑ j, s.left j * (F τ * perm n τ (perm n σ⁻¹ (s.right j))) =
        (if τ = σ then s.norm else 0) * F τ := by
    rw [← s.shifted,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_assoc,mul_comm (F τ)]
  simp only [h,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end Splitter

theorem op_ext {F G : Op n m}
    (h : ∀ H : R n m, applyOp F (embed n m H) = applyOp G (embed n m H)) : F = G := by
  obtain ⟨s⟩ := splitter_exists n m
  funext σ
  apply mul_left_cancel₀ s.norm_ne
  rw [← s.coefficient,← s.coefficient]
  exact Finset.sum_congr rfl fun _ _ => by rw [Splitter.right,perm_embed,h]

end IsoComm.V19.Hilb
