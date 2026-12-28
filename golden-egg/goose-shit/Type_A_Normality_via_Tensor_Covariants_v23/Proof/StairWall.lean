import Proof.StairSignCriterion
import Proof.StairComplete

/-!
# The smaller side of the first wall

Order paths by their smaller initial profile under transposition of
the first two columns. At equal initial levels keep the full step
order, without identifying the two paths.
-/
noncomputable section
namespace IsoComm.Chart.Stair.ModulePath

open MvPolynomial Equiv Word
variable {n m d k : ℕ} {P Q : PolyR (n+2) m} {a b z : Idx (n+2) m}
  {x y : Fin (n+2) → ℕ} {i j : Fin (n+2)}

def exchange (a : Idx (n+2) m) := moveIdx (flip n) a

@[simp] lemma exchange_fst (a : Idx (n+2) m) : (exchange a).1 = a.1 ∘ flip n := by
  simp [exchange,moveIdx,Word.flip]

@[simp] lemma exchange_exchange (a : Idx (n+2) m) : exchange (exchange a) = a :=
  moveIdx_inv (flip n) _

def low (a : Idx (n+2) m) := if a.1 0 < a.1 1 then exchange a else a

lemma low_le (a : Idx (n+2) m) : (low a).1 1 ≤ (low a).1 0 := by
  unfold low
  split <;> simp_all [Function.comp_apply]; omega

lemma low_eq (h : a.1 1 ≤ a.1 0) : low a = a := ite_eq_right h.not_gt

lemma low_flip (h : a.1 0 ≠ a.1 1) : low (exchange a) = low a := by
  unfold low
  simp only [exchange_exchange,exchange_fst,Function.comp_apply,flip_zero,flip_one]
  split_ifs <;> first | rfl | omega

lemma exchange_eq (h : x 0 = x 1) : x ∘ flip n = x := by
  funext i
  by_cases h0 : i = 0
  · simp [h0,h]
  by_cases h1 : i = 1
  · simp [h1,h]
  exact congrArg x (flip_of_ne h0 h1)

lemma exchange_before (h : x 1 < x 0) : Before x (x ∘ flip n) := by
  refine ⟨1, ht_lt.mpr (by simpa using h),?_⟩
  intro j hj
  by_cases h0 : j = 0
  · subst j
    rw [ht,ht,encoded_lt]
    simp only [Function.comp_apply,flip_one]
    exact Or.inr ⟨trivial,by simp⟩
  by_cases h1 : j = 1
  · subst j
    exact (h.asymm (by simpa using ht_lt.mp hj)).elim
  exact ((ht_lt.mp hj).ne (congrArg x (flip_of_ne h0 h1))).elim

lemma low_before (a : Idx (n+2) m) : low a = a ∨ Before (low a).1 a.1 := by
  unfold low
  split
  · next h =>
    right
    rw [exchange_fst]
    have he (x : Fin (n+2) → ℕ) : x ∘ flip n ∘ flip n = x := by ext i; simp
    simpa only [Function.comp_assoc,he (x:=a.1)] using
      (exchange_before (x := a.1 ∘ flip n) (by simpa using h))
  exact .inl rfl

def Bound (a : Idx (n+2) m) (P : PolyR (n+2) m) :=
  ∀ z, slice z P ≠ 0 → low z = a ∨ Lower (low z) a

def Below (a : Idx (n+2) m) (P : PolyR (n+2) m) :=
  ∀ z, slice z P ≠ 0 → Lower (low z) a

lemma Bound.sub (h : Bound a P) (g : Bound a Q) : Bound a (P-Q) := by
  intro z hz
  rw [slice_sub] at hz
  by_cases h0 : slice z P = 0
  · exact g z (fun hz' => hz (by rw [h0,hz',sub_self]))
  exact h z h0

lemma low_lower (h : Lower z a) : Lower (low z) a := by
  rcases low_before z with e|hb
  · rwa [e]
  exact Lower.trans (Or.inl hb) h

lemma Leading.bound (h : Leading a P) (ha : a.1 1 ≤ a.1 0) : Bound a P := by
  intro z hz
  by_cases he : z = a
  · exact .inl (he.symm ▸ low_eq ha)
  exact .inr (low_lower (h z hz he))

lemma Space.bound (hs : Space d P) (hn : P ≠ 0) :
    ∃ a, Balanced d a ∧ a.1 1 ≤ a.1 0 ∧ Bound a P ∧
      ∃ z, slice z P ≠ 0 ∧ low z = a := by
  have h : ∃ z, slice z P ≠ 0 := by
    by_contra! h
    exact hn (hs.eq_zero h)
  obtain ⟨S,hg,_,he⟩ := hs.exact
  have hnS : S.Nonempty := h.imp fun z hz => (he z).mpr hz
  obtain ⟨b,hb,hl⟩ := largest (hnS.image low)
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
  refine ⟨low z,?_,low_le z,?_,z,(he z).mp hz,rfl⟩
  · unfold low
    split
    · exact (hg z hz).move _
    exact hg z hz
  intro y hy
  exact or_iff_not_imp_left.mpr (hl _ (Finset.mem_image_of_mem _ ((he y).mpr hy)))

lemma Bound.lower (h : Bound a P) (hz : slice z P ≠ 0) (hlo : z.1 1 ≤ z.1 0)
    (hne : z ≠ a) : Lower z a := by
  have hh := h z hz
  rw [low_eq hlo] at hh
  exact hh.resolve_left hne

lemma Bound.not_before (h : Bound a P) (hz : slice z P ≠ 0) :
    ¬ Before a.1 (low z).1 := by
  intro hb
  rcases h z hz with e|he
  · rw [e] at hb; exact before_ne hb rfl
  exact irrefl _ (Lower.trans he (Or.inl hb))

lemma low_any (h : low z = a) : z = a ∨ z = exchange a := by
  unfold low at h
  split at h
  · right; rw [← h,exchange_exchange]
  exact .inl h

lemma Bound.at_equal (h : Bound a P) (ha : a.1 0 = a.1 1) (he : slice a P = 0) :
    Below a P := by
  intro z hz
  rcases h z hz with e|e
  · rcases low_any e with rfl|h
    · exact (hz he).elim
    have hs : z.1 = a.1 := by rw [h,exchange_fst,exchange_eq ha]
    rw [low_eq (by rw [hs,ha])] at e
    exact (hz (e.symm ▸ he)).elim
  exact e

end IsoComm.Chart.Stair.ModulePath
