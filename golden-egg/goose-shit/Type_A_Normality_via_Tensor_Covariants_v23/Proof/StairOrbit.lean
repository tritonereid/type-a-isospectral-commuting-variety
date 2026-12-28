import Proof.StairPoly

/-!
# Orbit sums from power sums

Expand a monomial averaged over permutations of the columns preserving
each initial level. To insert one power, multiply the shorter orbit sum
by its level's power sum. The repeated indices give shorter orbit sums.
The previously unused indices give equal terms by a transposition.
-/

noncomputable section
namespace IsoComm.Chart.Stair.Power

open MvPolynomial
variable {n m : ℕ}

def group (x : Fin n → ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => x ∘ σ = x)

@[simp] lemma mem_group {x : Fin n → ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ group x ↔ x ∘ σ = x := by
  classical
  simp [group]

lemma group_pos (x : Fin n → ℕ) : 0 < (group x).card :=
  Finset.card_pos.mpr ⟨1,mem_group.mpr rfl⟩

def fiber (x : Fin n → ℕ) (l : ℕ) := Finset.univ.filter (fun i => x i = l)

lemma fiber_sum (x : Fin n → ℕ) (l p : ℕ)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ group x) :
    (∑ i ∈ fiber x l, (X (σ i) : MvPolynomial (Fin n) ℂ) ^ p) =
      ∑ i ∈ fiber x l, X i ^ p := by
  refine Finset.sum_equiv σ ?_ (fun _ _ => rfl)
  intro j
  have he : x (σ j) = x j := congrFun (mem_group.mp hσ) _
  simp [fiber,he]

def orb (x : Fin n → ℕ) (s : Finset (Fin n)) (p : Fin n → ℕ) : MvPolynomial (Fin n) ℂ :=
  ∑ σ ∈ group x, ∏ i ∈ s, X (σ i) ^ p i

def extra (x : Fin n → ℕ) (s : Finset (Fin n)) (p : Fin n → ℕ) (q : ℕ) (j : Fin n) :
    MvPolynomial (Fin n) ℂ :=
  ∑ σ ∈ group x, X (σ j) ^ q * ∏ i ∈ s, X (σ i) ^ p i

lemma extra_total (x : Fin n → ℕ) (s : Finset (Fin n)) (p : Fin n → ℕ) (l q : ℕ) :
    (∑ j ∈ fiber x l, extra x s p q j) =
    (∑ j ∈ fiber x l, X j ^ q) * orb x s p := by
  rw [orb,Finset.mul_sum]
  unfold extra
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [← Finset.sum_mul,fiber_sum x l q hσ]

lemma extra_old (x : Fin n → ℕ) {s : Finset (Fin n)} (p : Fin n → ℕ) (q : ℕ)
    {j : Fin n} (hj : j ∈ s) :
    extra x s p q j = orb x s (fun i => (if i = j then q else 0) + p i) := by
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h (i : Fin n) :
      (X (σ i) : MvPolynomial (Fin n) ℂ) ^ (if i = j then q else 0) =
        if i = j then X (σ i) ^ q else 1 := by split <;> simp
  simp only [pow_add,Finset.prod_mul_distrib,h]
  rw [Finset.prod_ite_eq',ite_eq_left hj]

lemma mul_swap_mem {x : Fin n → ℕ} {j k : Fin n} (he : x j = x k)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ group x) : σ * Equiv.swap j k ∈ group x := by
  have hu (v : Fin n) : x (σ v) = x v := congrFun (mem_group.mp hσ) v
  apply mem_group.mpr
  funext v
  rw [Function.comp_apply,Equiv.Perm.mul_apply,hu]
  by_cases hv : v = j
  · rw [hv,Equiv.swap_apply_left,he]
  by_cases hk : v = k
  · rw [hk,Equiv.swap_apply_right,he]
  rw [Equiv.swap_apply_of_ne_of_ne hv hk]

lemma extra_new {x : Fin n → ℕ} {s : Finset (Fin n)} (p : Fin n → ℕ)
    {j k : Fin n} (he : x j = x k) (hj : j ∉ s) (hk : k ∉ s) :
    extra x s p (p k) j = orb x (insert k s) p := by
  refine Finset.sum_bij' (fun σ _ => σ * Equiv.swap j k)
    (fun σ _ => σ * Equiv.swap j k) (mul_swap_mem he) (mul_swap_mem he)
    (fun σ _ => by rw [mul_assoc,Equiv.swap_mul_self,mul_one])
    (fun σ _ => by rw [mul_assoc,Equiv.swap_mul_self,mul_one]) ?_
  intro σ _
  rw [Finset.prod_insert hk,Equiv.Perm.mul_apply,Equiv.swap_apply_right]
  refine congrArg (_ * ·) (Finset.prod_congr rfl ?_)
  intro i hi
  rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne
    (show i ≠ j from fun h => hj (h ▸ hi)) (show i ≠ k from fun h => hk (h ▸ hi))]

lemma recurrence (x : Fin n → ℕ) {s : Finset (Fin n)} (p : Fin n → ℕ)
    {k : Fin n} (hk : k ∉ s) :
    (fiber x (x k) \ s).card • orb x (insert k s) p =
    (∑ j ∈ fiber x (x k), X j ^ p k) * orb x s p -
      ∑ j ∈ fiber x (x k) ∩ s, extra x s p (p k) j := by
  rw [← extra_total,eq_sub_iff_add_eq,← Finset.sum_const]
  have hn : (∑ _j ∈ fiber x (x k) \ s, orb x (insert k s) p) =
      ∑ j ∈ fiber x (x k) \ s, extra x s p (p k) j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨h,hj⟩ := Finset.mem_sdiff.mp hj
    exact (extra_new p (Finset.mem_filter.mp h).2 hj hk).symm
  rw [hn]
  have hd : fiber x (x k) \ s = fiber x (x k) \ (fiber x (x k) ∩ s) := by
    ext j; simp
  rw [hd,Finset.sum_sdiff Finset.inter_subset_left]

end IsoComm.Chart.Stair.Power
