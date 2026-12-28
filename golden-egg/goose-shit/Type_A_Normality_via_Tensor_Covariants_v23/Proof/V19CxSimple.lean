import Proof.V19CxDiagY

/-!
# Simple zeros of the Vandermonde determinant on pairwise diagonals
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open Cx Depth RingTheory.Sequence MvPolynomial
open scoped Classical
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

open Matrix

variable (rep : Fin m → Fin m) (i : Fin m)

lemma unique_collision {a b : Fin m} (hab : a < b)
    (h : root rep {i} a = root rep {i} b) :
    (a = i ∧ b = rep i) ∨ (a = rep i ∧ b = i) := by
  by_cases ha : a = i
  · subst a
    have hb := hab.ne.symm
    simp [root,hb] at h
    exact Or.inl ⟨rfl,h.symm⟩
  by_cases hb : b = i
  · subst b
    simp [root,ha] at h
    exact Or.inr ⟨h,rfl⟩
  simp [root,ha,hb,hab.ne] at h

lemma simple_pair (n : ℕ) {a b : Fin m} (hab : a < b)
    (he : (a = i ∧ b = rep i) ∨ (a = rep i ∧ b = i)) :
    ∃ q, delta n (powers m) = (px n b - px n a) * q ∧ closeBoth rep {i} n q ≠ 0 := by
  have hne (j k : Fin m) (hjk : j < k) (h : j ≠ a ∨ k ≠ b) :
      closeBoth rep {i} n (px n k - px n j) ≠ 0 := by
    rw [map_sub,closeBoth_px,closeBoth_px,sub_ne_zero]
    intro h'
    have hw := unique_collision rep i hjk ((px_inj n m h').symm)
    rcases he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases hw with ⟨hj,hk⟩|⟨hj,hk⟩ <;>
      rcases h with h|h <;> omega
  let row (j : Fin m) := ∏ k ∈ Finset.Ioi j, (px n k - px n j)
  let inner := ∏ k ∈ (Finset.Ioi a).erase b, (px n k - px n a)
  let outer := ∏ j ∈ Finset.univ.erase a, row j
  have hrow : row a = (px n b - px n a) * inner :=
    (Finset.mul_prod_erase _ _ (Finset.mem_Ioi.mpr hab)).symm
  have hdet : delta n (powers m) = row a * outer := by
    rw [delta,vandermonde_eq,det_vandermonde]
    exact (Finset.mul_prod_erase _ row (Finset.mem_univ a)).symm
  refine ⟨inner * outer,by rw [hdet,hrow,mul_assoc],?_⟩
  rw [map_mul]
  apply mul_ne_zero
  · rw [show closeBoth rep {i} n inner = _ from map_prod _ _ _]
    exact Finset.prod_ne_zero_iff.mpr fun k hk => hne _ _
      (Finset.mem_Ioi.mp (Finset.mem_of_mem_erase hk)) (Or.inr (Finset.ne_of_mem_erase hk))
  · unfold outer row
    simp only [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j hj => Finset.prod_ne_zero_iff.mpr fun k hk =>
      hne _ _ (Finset.mem_Ioi.mp hk) (Or.inl (Finset.ne_of_mem_erase hj))

theorem simple_x (n : ℕ) (hi : i ≠ rep i) :
    ∃ q, delta n (powers m) = dx n rep i * q ∧ closeBoth rep {i} n q ≠ 0 := by
  rcases lt_or_gt_of_ne hi with h|h
  · obtain ⟨q,hq,hq'⟩ := simple_pair rep i n h (Or.inl ⟨rfl,rfl⟩)
    refine ⟨-q,?_,by rw [map_neg,neg_ne_zero]; exact hq'⟩
    rw [hq,dx,mul_neg,← neg_mul,neg_sub]
  · exact simple_pair rep i n h (Or.inr ⟨rfl,rfl⟩)

theorem cut_delta_y (n : ℕ) (hi : i ≠ rep i) :
    cut rep {i} n (delta n (yPowers m)) = 0 := by
  obtain ⟨q,hq,_⟩ := simple_x rep i n hi
  rw [← swap_delta,hq,map_mul,dx,map_sub,swap_px,swap_px,
    map_mul,map_sub,cut_py,cut_py,
    root_eq rep {i} (by simp [hi.symm]) (Finset.mem_singleton_self i),sub_self,zero_mul]

end IsoComm.V19.Hilb.Curve
