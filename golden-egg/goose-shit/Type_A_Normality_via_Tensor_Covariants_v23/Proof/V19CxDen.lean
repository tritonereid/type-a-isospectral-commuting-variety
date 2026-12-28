import Proof.V19Ideal

/-!
# Clearing denominators across affine intersections of the alternant blow-up
-/

noncomputable section
namespace IsoComm.V19.Hilb.Shrink
open Cx
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {i j : Fin (count n m)}

def minor (n m : ℕ) (i : Fin (count n m)) : K n m := embed n m (delta n (index n m i).1)

lemma minor_ne (i : Fin (count n m)) : minor n m i ≠ 0 :=
  fun h => (index n m i).2 (embed_zero.mp h)

def rat (i j : Fin (count n m)) : K n m := minor n m j / minor n m i

lemma rat_mem (hi : i ∈ S) (j : Fin (count n m)) : rat i j ∈ ordered n m S :=
  ratio_mem (index n m j).1 hi

@[simp] lemma rat_self (i : Fin (count n m)) : rat i i = 1 := div_self (minor_ne i)

lemma rat_ratio (i j : Fin (count n m)) (b : Box m) :
    rat i j * ratio b (index n m j) = ratio b (index n m i) := by
  change (minor n m j / minor n m i) * (embed n m (delta n b) / minor n m j) =
    embed n m (delta n b) / minor n m i
  rw [mul_comm,div_mul_div_cancel₀ (minor_ne j)]

lemma rat_rat (i j k : Fin (count n m)) : rat i j * rat j k = rat i k :=
  rat_ratio i j (index n m k).1

def den (i : Fin (count n m)) (S T : Finset (Fin (count n m))) : K n m :=
  ∏ j ∈ T, if j ∈ S then 1 else rat i j

lemma den_mem (hi : i ∈ S) (T : Finset (Fin (count n m))) : den i S T ∈ ordered n m S :=
  prod_mem fun j _ => by split <;> [exact one_mem _; exact rat_mem hi _]

lemma den_ratio (hi : i ∈ S) (hj : j ∈ T) (b : Box m) :
    den i S T * ratio b (index n m j) ∈ ordered n m S := by
  by_cases hs : j ∈ S
  · exact mul_mem (den_mem hi T) (ratio_mem b hs)
  have hd : den i S T = den i S (T.erase j) * rat i j := by
    unfold den
    rw [← Finset.prod_erase_mul T _ hj]
    simp [hs]
  rw [hd,mul_assoc,rat_ratio]
  exact mul_mem (den_mem hi _) (ratio_mem b hi)

lemma pow_more {u x : K n m} (hu : u ∈ ordered n m S)
    {k e : ℕ} (hk : u ^ k * x ∈ ordered n m S) (he : k ≤ e) :
    u ^ e * x ∈ ordered n m S := by
  rw [← Nat.sub_add_cancel he,pow_add,mul_assoc]
  exact mul_mem (pow_mem hu _) hk

lemma clear_ordered (hi : i ∈ S) {x : K n m} (hx : x ∈ ordered n m T) :
    ∃ k : ℕ, den i S T ^ k * x ∈ ordered n m S := by
  induction hx using Algebra.adjoin_induction with
  | mem _ hm =>
    obtain ⟨j,hj,b,rfl⟩ := hm
    exact ⟨1,by rw [pow_one]; exact den_ratio hi hj b⟩
  | algebraMap a => exact ⟨0,by rw [pow_zero,one_mul]; exact poly_mem _ _⟩
  | add a b _ _ ha hb =>
    obtain ⟨k,hk⟩ := ha
    obtain ⟨l,hl⟩ := hb
    refine ⟨k+l,?_⟩
    rw [mul_add]
    exact add_mem (pow_more (den_mem hi T) hk (by omega)) (pow_more (den_mem hi T) hl (by omega))
  | mul a b _ _ ha hb =>
    obtain ⟨k,hk⟩ := ha
    obtain ⟨l,hl⟩ := hb
    exact ⟨k+l,by rw [pow_add,mul_mul_mul_comm]; exact mul_mem hk hl⟩

lemma section_more {u x : K n m} {J : Finset (Fin n)} (hu : u ∈ ordered n m S)
    {k e : ℕ} (hk : u ^ k * x ∈ sections S J) (he : k ≤ e) :
    u ^ e * x ∈ sections S J := by
  rw [← Nat.sub_add_cancel he,pow_add,mul_assoc]
  exact mul_section (pow_mem hu _) hk

lemma clear_section (hi : i ∈ S) (J : Finset (Fin n)) {x : K n m} (hx : x ∈ sections T J) :
    ∃ k : ℕ, den i S T ^ k * x ∈ sections S J := by
  induction J using Finset.induction_on generalizing x with
  | empty =>
    rw [sections_empty] at hx ⊢
    exact clear_ordered hi hx
  | @insert a J ha ih =>
    obtain ⟨z,hz,rfl⟩ := in_sections.mp hx
    rw [idealProduct,Finset.prod_insert ha] at hz
    refine Submodule.mul_induction_on hz (fun u hu v hv => ?_) (fun u v hu hv => ?_)
    · obtain ⟨k,hk⟩ := clear_ordered hi u.property
      obtain ⟨l,hl⟩ := ih (in_ideal _ |>.mpr hv)
      obtain ⟨y,hy,he⟩ := in_sections.mp hl
      have h : (⟨_,hk⟩ : ordered n m S) ∈ universal S a :=
        fun r => (hu r).mul (ordered_regular a r (pow_mem (den_mem hi T) _))
      refine ⟨k+l,in_sections.mpr ⟨(⟨_,hk⟩ : ordered n m S) * y,?_,?_⟩⟩
      · rw [idealProduct,Finset.prod_insert ha]
        exact Ideal.mul_mem_mul h hy
      · change _ * y.val = _ * (u.val * v.val)
        rw [he,pow_add,mul_mul_mul_comm]
    · obtain ⟨k,hk⟩ := hu
      obtain ⟨l,hl⟩ := hv
      refine ⟨k+l,?_⟩
      change _ * (u.val + v.val) ∈ _
      rw [mul_add]
      exact add_mem (section_more (den_mem hi T) hk (by omega))
        (section_more (den_mem hi T) hl (by omega))

end IsoComm.V19.Hilb.Shrink
