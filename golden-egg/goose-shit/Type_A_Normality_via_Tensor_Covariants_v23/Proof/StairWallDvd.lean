import Proof.StairWallEdge

/-!
# Local divisibility at the first wall
-/
noncomputable section
namespace IsoComm.Chart.Stair.ModulePath

open MvPolynomial Equiv Word
variable {n m d k : ℕ} {P Q : PolyR (n+2) m} {a b z : Idx (n+2) m}
  {x y : Fin (n+2) → ℕ} {i j : Fin (n+2)}

open Separator
section
variable {S : Finset (Idx (n+2) m)} {F : Idx (n+2) m → Y (n+2)}

theorem local_leading {r : ℕ} (hp : Order i j (d+r) (poly S F))
    (hs : ∀ z ∈ S, ∀ i, degree z.2 i = d)
    (ha : a ∈ S) (hl : ∀ z ∈ S, z ≠ a → fuse i j a = fuse i j z → F z ≠ 0 → Lower z a) (hij : i < j)
    (hc : Touch a.1 a.2 i j) : (X i - X j) ^ (cost a.1 a.2 i j + r) ∣ F a := by
  obtain ⟨t,ht⟩ := cut_of_touch hij (hs a ha i) (hs a ha j) hc
  let B := starts a.1 i j
  let U := marks a.1 a.2 i j t
  have hb : B.card + U.card + cost a.1 a.2 i j ≤ d :=
    ht.count hij (hs a ha i) (hs a ha j)
  have hm := hp.moment a B U (q:=cost a.1 a.2 i j + r) (by omega)
  rw [Finset.sum_eq_single_of_mem a ha,ite_eq_left rfl] at hm
  · exact (weight_self (starts_ne a.1 i j) U).dvd_mul_left.mp hm
  intro z hz hne
  split
  · rename_i he
    by_cases hw : testWeight i a B U z = 0
    · rw [hw,zero_mul]
    by_cases hF : F z = 0
    · rw [hF,mul_zero]
    exfalso
    have hx := fuse_same hij.ne he
    have hstep := lower_pair hij (hl z hz hne he hF) (fun _ h k => (fuse_outside he h k).1) hx
    rcases hstep with h|⟨_,u,hpre,hlt⟩
    · exact weight_start hw (starts_mem hij hx h)
    have hu := earlier_forces hij (fuse_steps he u) hlt
    have hn : z.2 u ≠ a.2 u := by intro e; simp [e] at hlt
    rcases lt_or_ge u.val t with h|h
    · exact hn (weight_steps hw u (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,h,hu⟩)))
    have hsame := same_lesser (hs a ha i) (hs a ha j) (hs z hz i) (hs z hz j)
      (fun v hv => hpre v (by omega)) (weight_steps hw) u
    unfold lesser at hsame
    have hu' := fuse_steps he u
    split at hsame <;> grind
  · rfl

end

lemma Bound.outer_dvd (h : Bound a P) (hs : Space d P) (hp : PairDivisible d P)
    (ha : a.1 1 ≤ a.1 0) (hij : i < j) (ho : Outside i j) :
    (X i - X j)^cost a.1 a.2 i j ∣ slice a P := by
  by_cases hn : slice a P = 0
  · rw [hn]; exact dvd_zero _
  rcases Nat.eq_zero_or_pos (cost a.1 a.2 i j) with e|hc
  · rw [e,pow_zero]; exact one_dvd _
  obtain ⟨S,hg,he,hz⟩ := hs.exact
  have he' := order_of_pair hp hij.ne
  conv at he' => arg 4; rw [he]
  obtain ⟨t,ht⟩ := exists_cut hij (hg a ((hz a).mpr hn) i) (hg a ((hz a).mpr hn) j) hc
  exact local_leading (r:=0) he' hg ((hz a).mpr hn)
    (fun z _ hne hf h0 => h.outer ha ho h0 hne hf) hij ⟨t,ht.bound,ht.levels⟩

lemma Bound.equal_dvd (h : Bound a P) (hs : Space d P)
    (hp : Order 0 1 (d+1) P) (ha : a.1 0 = a.1 1) :
    (X 0 - X 1)^(cost a.1 a.2 0 1 + 1) ∣ slice a P := by
  by_cases hn : slice a P = 0
  · rw [hn]; exact dvd_zero _
  obtain ⟨S,hg,he,hz⟩ := hs.exact
  conv at hp => arg 4; rw [he]
  exact local_leading hp hg ((hz a).mpr hn)
    (fun _ _ hne hf h0 => h.first ha.symm.le h0 hne hf (fun h => (h ha).elim))
    (by simp) (touch_of_eq _ ha)

lemma Bound.unequal_dvd (h : Bound a P) (hs : Space d P)
    (hp : Order 0 1 (d+1) P) (ha : a.1 1 < a.1 0) :
    (X 0 - X 1)^cost a.1 a.2 0 1 ∣ slice a P := by
  by_cases hn : slice a P = 0
  · rw [hn]; exact dvd_zero _
  rcases Nat.eq_zero_or_pos (cost a.1 a.2 0 1) with e|hc
  · rw [e,pow_zero]; exact one_dvd _
  obtain ⟨S,hg,he,hz⟩ := hs.exact
  have hij : (0:Fin (n+2)) < 1 := by simp
  obtain ⟨t,ht⟩ := exists_cut hij (hg a ((hz a).mpr hn) _) (hg a ((hz a).mpr hn) _) hc
  conv at hp => arg 4; rw [he]
  have hh := hp.test (xVar 0) (fun _ h => by cases h) (a.1 1)
  have hu : IsUnit (C ((a.1 0:ℂ) - a.1 1) : Y (n+2)) :=
    IsUnit.map _ (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast ha.ne')))
  apply hu.dvd_mul_left.mp
  refine local_leading (r:=0) hh hg ((hz a).mpr hn) ?_ hij ⟨t,ht.bound,ht.levels⟩
  intro z _ hne hf h0
  apply h.first ha.le (right_ne_zero_of_mul h0) hne hf
  intro _ he0
  simp [exps_x,he0] at h0

lemma first_or_outside (hij : i < j) : i = 0 ∧ j = 1 ∨ Outside i j := by
  unfold Outside
  have : (0:Fin (n+2)) < 1 := by simp
  grind

lemma Bound.factor_pos (h : Bound a P) (hs : Space d P) (hp : PairDivisible d P)
    (ho : Order 0 1 (d+1) P) (ha : a.1 1 < a.1 0) :
    factor (blockers a.1 a.2) a.2 ∣ slice a P := by
  apply all_factors
  intro i j hij
  rcases first_or_outside hij with ⟨rfl,rfl⟩|h'
  · exact h.unequal_dvd hs ho ha
  exact h.outer_dvd hs hp ha.le hij h'

lemma Bound.factor_eq (h : Bound a P) (hs : Space d P) (hp : PairDivisible d P)
    (ho : Order 0 1 (d+1) P) (ha : a.1 0 = a.1 1) :
    factor (blockers a.1 a.2) a.2 * (X 0-X 1) ∣ slice a P := by
  obtain ⟨p,hp'⟩ := h.equal_dvd hs ho ha
  rw [pow_succ,mul_right_comm] at hp'
  rw [hp']
  apply mul_dvd_mul _ (dvd_refl _)
  apply all_factors
  intro i j hij
  rcases first_or_outside hij with ⟨rfl,rfl⟩|h'
  · exact dvd_mul_right _ _
  have hh := h.outer_dvd hs hp ha.symm.le hij h'
  rw [hp'] at hh
  have h10 : (1:Fin (n+2)) ≠ 0 := by simp
  have h₀ : IsRelPrime (X i - X j : Y (n+2)) (X 0 - X 1) := by
    unfold Outside at h'
    exact relPrime_yDiff hij.ne' h10 (by grind) (by grind)
  exact h₀.pow_left.dvd_of_dvd_mul_right hh

end IsoComm.Chart.Stair.ModulePath
