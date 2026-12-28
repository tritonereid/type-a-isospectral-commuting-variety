import Proof.StairTop

/-!
# Elimination of a complete level

The terms removed during chronological descent supply signed lifts
that add to the required average on the whole level.
-/
noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial
variable {n m d : ℕ} {x : Fin n → ℕ} {P Q : PolyR n m}

lemma before_ne {x y : Fin n → ℕ} (h : Before x y) : x ≠ y := by
  rintro rfl
  obtain ⟨i,hi,_⟩ := h
  exact lt_irrefl _ hi

lemma pair_sub (h : PairDivisible d P) (k : PairDivisible d Q) : PairDivisible d (P-Q) := by
  intro i j hij g x y c u v
  unfold pairPolynomial
  rw [map_sub]
  exact dvd_sub (h i j hij g x y c u v) (k i j hij g x y c u v)

theorem lift_level (hd : 0 < d) (hx : Monotone x) (h : Band d x P)
    (hp : PairDivisible d P) : Lift d x P := by
  obtain ⟨S,F,rfl,hS⟩ := h
  suffices main : ∀ a : Idx n m, ∀ S F, PairDivisible d (poly S F) →
      (∀ z ∈ S, ∀ i, degree z.2 i = d) → (a.1 = x ∨ Before a.1 x) →
      a ∈ S → (∀ z ∈ S, z ≠ a → Lower z a) → Lift d x (poly S F) by
    rcases S.eq_empty_or_nonempty with h|h
    · exact Lift.vanish (slice_twistSum _ _ _ _ (by simp [h]))
    obtain ⟨a,ha,hl⟩ := largest h
    exact main a S F hp (fun z hz => (hS z hz).1) (hS a ha).2 ha hl
  intro a
  induction a using (lower_wf n m).induction with
  | h a ih =>
    intro S F hp hs hu ha hl
    rcases hu with rfl|hu
    case inr =>
      refine Lift.vanish (slice_twistSum _ _ _ _ ?_)
      intro z hz
      by_cases he : z = a
      · rw [he]; exact before_ne hu
      rcases hl z hz he with h|⟨h,_⟩
      · exact before_ne (h.trans hu)
      rw [h]; exact before_ne hu
    obtain ⟨T,G,hT,hg,hlt,he,hm,hL⟩ := top_term hd (hs a ha) hx
    obtain ⟨p,hp'⟩ := all_factors a.1 a.2 (P := F a)
      (fun _ _ hij => leading_dvd hp hs ha hl hij)
    rw [← he] at hp'
    obtain ⟨H,hH⟩ := poly_diff S T F (fun z => G z * p) ha hT hp'
    rw [poly_scale] at hH
    have hpair : PairDivisible d (poly ((S ∪ T).erase a) H) := by
      rw [← hH]
      exact pair_sub hp (hm.mul (y_zero p)).pair
    have hrest : Lift d a.1 (poly ((S ∪ T).erase a) H) := by
      rcases ((S ∪ T).erase a).eq_empty_or_nonempty with h|h
      · exact Lift.vanish (slice_twistSum _ _ _ _ (by simp [h]))
      obtain ⟨b,hb',hlb⟩ := largest h
      obtain ⟨hne,hbST⟩ := Finset.mem_erase.mp hb'
      have hlt' : Lower b a := (Finset.mem_union.mp hbST).elim
        (fun h => hl b h hne) (fun h => hlt b h hne)
      refine ih b hlt' _ _ hpair ?_ (hlt'.elim Or.inr (fun h => Or.inl h.1)) hb' hlb
      exact fun z hz => (Finset.mem_union.mp (Finset.mem_erase.mp hz).2).elim
        (fun h => hs z h) (fun h => hg z h)
    rw [← hH] at hrest
    simpa only [sub_add_cancel] using hrest.add (hL p)

theorem skew_level (hd : 0 < d) (hx : Monotone x) (h : Band d x P)
    (hp : PairDivisible d P) (he : Skew d P) :
    ∃ Q : PolyR n m, Band d x Q ∧ Generated d Q ∧ Skew d Q ∧
      ∀ g, slice (x,g) Q = slice (x,g) P := by
  obtain ⟨Q,hb,hg,hs,ha⟩ := lift_level hd hx h hp
  have hh : twistSum d x P = ((Power.group x).card : ℂ) • P := by
    rw [twistSum,Nat.cast_smul_eq_nsmul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun τ _ => he.twist τ
  let k := ((Power.group x).card : ℂ)⁻¹
  refine ⟨k • Q,hb.smul k,hg.smul k,hs.smul k,fun g => ?_⟩
  rw [slice_smul,ha,hh,slice_smul]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Power.group_pos x).ne') _

end IsoComm.Chart.Stair
