import Proof.StairSpace
import Proof.CRTpower

/-!
# Triangular reduction for individual collision conditions
-/
noncomputable section
namespace IsoComm.Chart.Stair.ModulePath

open MvPolynomial Equiv
variable {n m d : ℕ} {P Q : PolyR n m} {a b : Idx n m} {i j : Fin n}


lemma along_of_pair (h : PairDivisible d P) (hij : i < j) : Along i j d P :=
  ⟨order_of_pair h hij.ne,h i j hij.ne,h j i hij.ne'⟩

lemma Along.sub (h : Along i j d P) (g : Along i j d Q) : Along i j d (P-Q) := by
  refine ⟨h.1.sub g.1,?_,?_⟩
  · intro G x y c u v
    rw [pairPolynomial,map_sub]
    exact dvd_sub (h.2.1 G x y c u v) (g.2.1 G x y c u v)
  intro G x y c u v
  rw [pairPolynomial,map_sub]
  exact dvd_sub (h.2.2 G x y c u v) (g.2.2 G x y c u v)

lemma Along.mul (h : Along i j d P) (Q : PolyR n m) : Along i j d (P*Q) := by
  rw [mul_comm]
  refine ⟨h.1.mul Q,?_,?_⟩
  · intro G x y c u v
    rw [pairPolynomial,map_mul]
    exact dvd_mul_of_dvd_right (h.2.1 G x y c u v) _
  intro G x y c u v
  rw [pairPolynomial,map_mul]
  exact dvd_mul_of_dvd_right (h.2.2 G x y c u v) _

lemma Along.zero (i j : Fin n) (d : ℕ) : Along i j d (0 : PolyR n m) := by
  refine ⟨⟨?_⟩,?_,?_⟩ <;> intros <;> simp [pairPolynomial]

lemma Along.add (h : Along i j d P) (g : Along i j d Q) : Along i j d (P+Q) := by
  simpa using h.sub ((Along.zero i j d).sub g)

lemma leading_of_slice (h : ∀ z, Lower a z → slice z P = 0) : Leading a P := by
  intro z hz hn
  by_contra he
  exact hn (Std.Trichotomous.trichotomous z a he (fun g => hz (h z g)))

lemma Leading.zero (h : Leading a P) (hb : Lower a b) : slice b P = 0 := by
  by_contra hn
  have he : b ≠ a := by rintro rfl; exact irrefl _ hb
  exact irrefl _ (hb.trans (h b hn he))

lemma Leading.mul (h : Leading a P) (hp : Space d P) (p : Y n) :
    Leading a (P * rename yVar p) := by
  intro z hz
  rw [hp.slice_mul] at hz
  exact h _ (left_ne_zero_of_mul hz)

lemma Space.maximal (h : Space d P) (hne : P ≠ 0) :
    ∃ a, slice a P ≠ 0 ∧ Leading a P := by
  obtain ⟨S,_,_,he⟩ := h.exact
  have hn : S.Nonempty := by
    by_contra! he'
    exact hne (h.eq_zero (by simpa [he'] using he))
  obtain ⟨a,ha,hl⟩ := largest hn
  exact ⟨a,(he a).mp ha,fun z hz => hl z ((he z).mpr hz)⟩

lemma Along.dvd (hp : Along i j d P) (hs : Space d P) (hl : Leading a P) (hij : i < j) :
    (X i - X j)^cost a.1 a.2 i j ∣ slice a P := by
  by_cases hne : slice a P = 0
  · rw [hne];exact dvd_zero _
  obtain ⟨S,hg,he,hz⟩ := hs.exact
  have ha := (hz a).mpr hne
  rcases Nat.eq_zero_or_pos (cost a.1 a.2 i j) with h0|hc
  · rw [h0,pow_zero]; exact one_dvd _
  obtain ⟨B,U,hb,h0,_,hsep⟩ := separator hij (hg a ha i) (hg a ha j) hc
  have ho := hp.1
  conv at ho => arg 4; rw [he]
  have hm := ho.moment a B U hb
  rw [Finset.sum_eq_single_of_mem a ha,ite_eq_left rfl] at hm
  · exact (weight_self h0 U).dvd_mul_left.mp hm
  intro z hZ hna
  split
  · rename_i he'
    by_cases hw : testWeight i a B U z = 0
    · rw [hw,zero_mul]
    have hx := fuse_same hij.ne he'
    have hstep := lower_pair hij (hl z ((hz z).mp hZ) hna)
      (fun _ h k => (fuse_outside he' h k).1) hx
    exact (hsep z.1 z.2 (hg z hZ i) (hg z hZ j) hx (fuse_steps he')
      (weight_start hw) (weight_steps hw) hstep).elim
  · rfl

variable {E : Fin n → Fin n → Prop} {p : Y n}

lemma localFactor_dvd (hd : ∀ i j, i < j → E i j → (X i - X j)^cost a.1 a.2 i j ∣ p) :
    localFactor E a ∣ p := by
  classical
  unfold localFactor
  refine Finset.prod_dvd_of_isRelPrime ?_ (fun i _ => Finset.prod_dvd_of_isRelPrime ?_ ?_)
  · intro i _ k _ hik
    refine IsRelPrime.prod_left fun j hj => IsRelPrime.prod_right fun l hl => ?_
    have hij := (Finset.mem_filter.mp hj).2
    have hkl := (Finset.mem_filter.mp hl).2
    exact (relPrime_yDiff hij.ne' hkl.ne' (by grind) (by grind)).pow
  · intro j hj l hl hjl
    have hij := (Finset.mem_filter.mp hj).2
    have hil := (Finset.mem_filter.mp hl).2
    exact (relPrime_yDiff hij.ne' hil.ne' (by grind) (by grind)).pow
  · intro j hj
    split
    · exact hd _ _ (Finset.mem_filter.mp hj).2 (by assumption)
    · rw [pow_zero];exact one_dvd _

lemma factor_edge (a : Idx n m) (hij : i < j) :
    (X i - X j)^cost a.1 a.2 i j ∣ factor (blockers a.1 a.2) a.2 := by
  rw [factor_blockers]
  exact dvd_trans (Finset.dvd_prod_of_mem (fun j => (X i - X j : Y n)^cost a.1 a.2 i j)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩))
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

lemma LocalSharp.lift (h : LocalSharp E d a) (p : Y n)
    (hd : ∀ i j, i < j → E i j → (X i - X j)^cost a.1 a.2 i j ∣ p) :
    ∃ P, Space d P ∧ Leading a P ∧ slice a P = p ∧
      ∀ i j, i < j → E i j → Along i j d P := by
  obtain ⟨Q,hs,hl,he,hg⟩ := h
  obtain ⟨r,rfl⟩ := localFactor_dvd hd
  refine ⟨_,hs.mul r,hl.mul hs r,?_,fun _ _ h h' => (hg _ _ h h').mul _⟩
  rw [hs.slice_mul,he]

end IsoComm.Chart.Stair.ModulePath
