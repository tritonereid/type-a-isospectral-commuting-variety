import Proof.StairAlong

/-!
# Simultaneous completion on a subset of the pairs
-/
noncomputable section
namespace IsoComm.Chart.Stair.ModulePath

open MvPolynomial Equiv
variable {n m d : ℕ} {P Q : PolyR n m} {a b : Idx n m} {i j : Fin n}


variable {E : Fin n → Fin n → Prop} {K : Idx n m → Prop}

def PartialOn (E : Fin n → Fin n → Prop) (d : ℕ) (K : Idx n m → Prop)
    (P : PolyR n m) : Prop :=
  ∀ i j, i < j → E i j → ∃ Q, Space d Q ∧ Along i j d Q ∧
    ∀ z, K z → slice z Q = slice z P

def PartialAll (d : ℕ) (K : Idx n m → Prop) (P : PolyR n m) : Prop :=
  ∀ i j, i < j → ∃ Q, Space d Q ∧ Along i j d Q ∧
    ∀ z, K z → slice z Q = slice z P

lemma PartialAll.mono {K' : Idx n m → Prop} (h : PartialAll d K P)
    (f : ∀ z, K' z → K z) : PartialAll d K' P := by
  intro i j hij
  obtain ⟨Q,hq,hu,hv⟩ := h i j hij
  exact ⟨Q,hq,hu,fun z hz => hv z (f z hz)⟩

lemma PartialOn.sub (h : PartialOn E d K P) (hs : Space d Q)
    (hg : ∀ i j, i < j → E i j → Along i j d Q) : PartialOn E d K (P-Q) := by
  intro i j hij he
  obtain ⟨R,hr,hu,hv⟩ := h i j hij he
  exact ⟨R-Q,hr.sub hs,hu.sub (hg i j hij he),
    fun z hz => by rw [slice_sub,slice_sub,hv z hz]⟩

lemma Leading.cancel (hl : Leading a P) (hk : Leading a Q) (he : slice a Q = slice a P)
    (hb : slice b (P-Q) ≠ 0) : Lower b a := by
  rw [slice_sub] at hb
  have hne : b ≠ a := by rintro rfl;exact hb (sub_eq_zero.mpr he.symm)
  by_cases h : slice b P = 0
  · exact hk b (fun hz => hb (by rw [hz,h,sub_self])) hne
  exact hl b h hne

lemma PartialOn.dvd (h : PartialOn E d K P)
    (hK : ∀ x y, K x → Lower x y → K y) (ha : K a) (hl : Leading a P)
    (hij : i < j) (he : E i j) :
    (X i - X j)^cost a.1 a.2 i j ∣ slice a P := by
  obtain ⟨Q,hs,hp,hq⟩ := h i j hij he
  rw [← hq a ha]
  apply hp.dvd hs _ hij
  exact leading_of_slice fun z hz => (hq z (hK a z ha hz)).trans (hl.zero hz)

theorem simultaneous
    (hg : ∀ a : Idx n m, Balanced d a → LocalSharp E d a)
    (hu : ∀ x y, K x → Lower x y → K y) (hs : Space d P) (h : PartialOn E d K P) :
    ∃ Q, Space d Q ∧ (∀ i j, i < j → E i j → Along i j d Q) ∧
      ∀ z, K z → slice z Q = slice z P := by
  suffices H : ∀ a : Idx n m, ∀ P : PolyR n m, Space d P → PartialOn E d K P →
      slice a P ≠ 0 → Leading a P →
      ∃ Q, Space d Q ∧ (∀ i j, i < j → E i j → Along i j d Q) ∧
        ∀ z, K z → slice z Q = slice z P by
    by_cases he : P = 0
    · subst P;exact ⟨0,.zero _,fun _ _ _ _ => .zero ..,fun _ _ => rfl⟩
    obtain ⟨a,ha,hl⟩ := hs.maximal he
    exact H a P hs h ha hl
  intro a
  induction a using (lower_wf n m).induction with
  | h a ih =>
    intro R hr hc hn hl
    by_cases ha : K a
    · obtain ⟨Q,hq,hk,hv,hgq⟩ :=
        (hg a (hr.balanced hn)).lift (slice a R) (fun _ _ h1 h2 => hc.dvd hu ha hl h1 h2)
      by_cases h0 : R-Q = 0
      · exact ⟨Q,hq,hgq,fun _ _ => by rw [sub_eq_zero.mp h0]⟩
      have hD := hr.sub hq
      obtain ⟨b,hb,hlb⟩ := hD.maximal h0
      obtain ⟨T,ht,htg,htt⟩ := ih b (hl.cancel hk hv hb) _ hD (hc.sub hq hgq) hb hlb
      refine ⟨T+Q,ht.add hq,fun i j hij hE => (htg i j hij hE).add (hgq i j hij hE),?_⟩
      intro z hz
      rw [slice_add,htt z hz,slice_sub,sub_add_cancel]
    refine ⟨0,.zero _,fun _ _ _ _ => .zero ..,?_⟩
    intro z hz
    rw [slice_zero]
    symm
    by_contra hne
    exact ha (hu z a hz (hl z hne (fun e => ha (e ▸ hz))))

end IsoComm.Chart.Stair.ModulePath
