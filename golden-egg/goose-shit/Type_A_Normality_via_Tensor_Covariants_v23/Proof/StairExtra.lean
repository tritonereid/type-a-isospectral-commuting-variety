import Proof.StairParity
import Proof.StairEliminate

/-!
# Leading coefficient of the opposite parity

At a pair of columns that cross or touch, the ordinary separating test
uses d minus their crossing count derivatives. One extra order along
the pair therefore gives one extra factor on the leading coefficient.
-/
noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial Separator
variable {n m d : ℕ} {i j : Fin n} {a : Idx n m}
variable {S : Finset (Idx n m)} {F : Idx n m → Y n}

def Touch (x : Fin n → ℕ) (c : Fin m → Fin n) (i j : Fin n) : Prop :=
  ∃ t ≤ m, (x j < x i ∧ Ht x c t i = Ht x c t j + 1) ∨
    (x i ≤ x j ∧ Ht x c t i = Ht x c t j)

lemma touch_of_eq (c : Fin m → Fin n) {x : Fin n → ℕ} (he : x i = x j) : Touch x c i j :=
  ⟨0,Nat.zero_le _,.inr ⟨he.le,by simpa using he⟩⟩

lemma cut_of_touch {x : Fin n → ℕ} {c : Fin m → Fin n} (hij : i < j)
    (hi : degree c i = d) (hj : degree c j = d) (h : Touch x c i j) :
    ∃ t, Cut x c i j t := by
  rcases Nat.eq_zero_or_pos (cost x c i j) with h0|hp
  · obtain ⟨t,ht,he⟩ := h
    refine ⟨t,ht,he,?_⟩
    intro u hu hu'
    have hc : 0 < cost x c i j := Finset.card_pos.mpr
      ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hu'⟩⟩
    exact absurd h0 hc.ne'
  exact exists_cut hij hi hj hp

theorem leading_dvd_order {r : ℕ} (hp : Order i j (d+r) (poly S F))
    (hs : ∀ z ∈ S, ∀ i, degree z.2 i = d)
    (ha : a ∈ S) (hl : ∀ z ∈ S, z ≠ a → Lower z a) (hij : i < j)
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
    exfalso
    have hx := fuse_same hij.ne he
    have hstep := lower_pair hij (hl z hz hne) (fun _ h k => (fuse_outside he h k).1) hx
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

theorem leading_dvd_parity (hp : PairDivisible d (poly S F))
    (hs : ∀ z ∈ S, ∀ i, degree z.2 i = d)
    (ha : a ∈ S) (hl : ∀ z ∈ S, z ≠ a → Lower z a) (hij : i < j)
    (he : permuteCols (Equiv.swap i j) (poly S F) = C ((-1:ℂ)^(d+1)) * poly S F)
    (hc : Touch a.1 a.2 i j) : (X i - X j) ^ (cost a.1 a.2 i j + 1) ∣ F a :=
  leading_dvd_order (order_of_pair_parity hp hij.ne he) hs ha hl hij hc

end IsoComm.Chart.Stair
