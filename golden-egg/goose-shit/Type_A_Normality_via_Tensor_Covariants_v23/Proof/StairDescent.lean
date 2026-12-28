import Proof.StairGap
import Proof.PathShift
import Proof.StairSmall

/-!
# Descent at the first wall

At distinct initial levels the smaller side has positive first exponent.
At equal levels the extra order supplies an extra vertical difference.
Both constructions use one lower homogeneous component. Inside a fixed
component the induction is in the well-founded polarized path order.
-/
noncomputable section
namespace IsoComm.Chart.Stair.ModulePath

open MvPolynomial Equiv Word
variable {n m d k : ℕ} {P Q : PolyR (n+2) m} {a b z : Idx (n+2) m}
  {x y : Fin (n+2) → ℕ} {i j : Fin (n+2)}

lemma Leading.gap_slice (h : Leading a P) (hs : Space d P) (ha : a.1 1 < a.1 0) :
    slice a (gap d P) = slice a P := by
  have he : Lower a (exchange a) := Or.inl (by rw [exchange_fst]; exact exchange_before ha)
  rw [gap,slice_sub,hs.reflect _ _ (h.zero he),sub_zero]

def Prior (n m d k : ℕ) :=
  ∀ l < k, ∀ Q : PolyR (n+2) m, Space d Q → PairDivisible d Q →
    Generated d (homogeneousComponent l Q)

def Reduces (a : Idx (n+2) m) (d k : ℕ) :=
  ∀ R : PolyR (n+2) m, Space d R → PairDivisible d R → Order 0 1 (d+1) R →
    Below a R → Generated d (homogeneousComponent k (gap d R))

lemma gap_equal (h : ∀ b : Idx (n+2) m, Balanced d b → Sharp d b)
    (ih : Prior n m d k) (hr : Reduces a d k) (ha : Balanced d a)
    (hb : Bound a P) (hs : Space d P) (hp : PairDivisible d P)
    (ho : Order 0 1 (d+1) P) (he : a.1 0 = a.1 1) :
    Generated d (homogeneousComponent k (gap d P)) := by
  obtain ⟨p,hp'⟩ := hb.factor_eq hs hp ho he
  obtain ⟨Q,hq,hu,hl,heq,hg,ht⟩ := step_difference a ha h ih p
  have hbe := hb.sub (hl.bound he.symm.le)
  have hlow := hbe.at_equal he (by rw [slice_sub,hp',heq,sub_self])
  have hh := hr _ (hs.sub hq) (pair_sub hp hu) (ho.sub ht) hlow
  rw [gap_sub,map_sub] at hh
  simpa only [sub_add_cancel] using hh.add (component_gap hg)

lemma gap_distinct (h : ∀ b : Idx (n+2) m, Balanced d b → Sharp d b)
    (ih : Prior n m d k) (hr : Reduces a d k) (ha : Balanced d a)
    (hb : Bound a P) (hs : Space d P) (hp : PairDivisible d P)
    (he : a.1 1 < a.1 0) :
    Generated d (homogeneousComponent k (gap d P)) := by
  have hbg := hb.gap hs he
  have hpg := gap_pair hp
  have hog := gap_opposite d P
  obtain ⟨p,hp'⟩ := hbg.factor_pos hs.gap hpg (hog.order hpg) he
  obtain ⟨Q,hq,hu,hl,heq,hg⟩ := step_positive a ha (Nat.zero_le _ |>.trans_lt he) h ih p
  have hbe := hbg.sub ((hl.bound he.le).gap hq he)
  have hse := hs.gap.sub hq.gap
  have hpe := pair_sub hpg (gap_pair hu)
  have hoe := hog.sub (gap_opposite d Q)
  have hlow := hbe.at_opposite hse hoe (by rw [slice_sub,hl.gap_slice hq he,heq,hp',sub_self])
  have hh := hoe.of_gap (hr _ hse hpe (hoe.order hpe) hlow)
  rw [map_sub] at hh
  simpa only [sub_add_cancel] using hh.add (component_gap hg)

lemma gap_zero (d k : ℕ) :
    Generated d (homogeneousComponent k (gap d (0 : PolyR (n+2) m))) := by
  simp only [gap,twisted,map_zero,mul_zero,sub_zero]
  exact .zero _

theorem gap_induction (h : ∀ b : Idx (n+2) m, Balanced d b → Sharp d b)
    (ih : Prior n m d k) (hs : Space d P) (hp : PairDivisible d P)
    (ho : Order 0 1 (d+1) P) :
    Generated d (homogeneousComponent k (gap d P)) := by
  suffices H : ∀ a : Idx (n+2) m, ∀ R : PolyR (n+2) m, Balanced d a → a.1 1 ≤ a.1 0 →
      Bound a R → Space d R → PairDivisible d R → Order 0 1 (d+1) R →
        Generated d (homogeneousComponent k (gap d R)) by
    by_cases h0 : P = 0
    · subst P; exact gap_zero _ _
    obtain ⟨b,hb,hl,hu,_⟩ := hs.bound h0
    exact H b P hb hl hu hs hp ho
  intro a
  induction a using (lower_wf (n+2) m).induction with
  | h a hind =>
    intro R ha h₀ hb hR hpR hoR
    have hr : Reduces a d k := by
      intro T hT hpT hoT hl
      by_cases h0 : T = 0
      · subst T; exact gap_zero _ _
      obtain ⟨b,hb,he,hB,z,hz,rfl⟩ := hT.bound h0
      exact hind _ (hl z hz) T hb he hB hT hpT hoT
    rcases h₀.lt_or_eq with he|he
    · exact gap_distinct h ih hr ha hb hR hpR he
    exact gap_equal h ih hr ha hb hR hpR hoR he.symm

theorem theorem11_of_three (h : ThreeCases) : Theorem11 := by
  apply theorem11_of_parity
  intro n m d hd P hs hp ho k ih
  have hq : opposite d P := ho
  exact hq.of_gap (gap_induction (fun _ => sharp_of_three h) ih hs hp (hq.order hp))

end IsoComm.Chart.Stair.ModulePath
