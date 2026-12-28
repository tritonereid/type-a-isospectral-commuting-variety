import Proof.WordSwap

/-!
# Triangular lifting with support conditions

Support restrictions inherited by every pivot can be imposed on the
triangular lifts. In particular we retain the orbit bound and, when the
leading word contains the first x variable, its divisibility by that variable.
-/
noncomputable section
open MvPolynomial
namespace IsoComm.Chart.Word
variable {n r D : ℕ}

theorem complete_restricted (T : Word n r D → Prop)
    (hT : ∀ m q i j, m.Pivot i j → q ∈ m.Row i j → T q → T m)
    (m : Word n r D) (F : Family n r D)
    (h : ∀ q, m ≤ q → Correct F q) (hF : ∀ q, ¬T q → Correct F q) :
    ∃ G : space n r D, (∀ q, m ≤ q → G.val q = F q) ∧ (∀ q, ¬T q → G.val q = F q) := by
  classical
  let _ : WellFoundedLT (Word n r D) := Finite.to_wellFoundedLT
  induction m using WellFoundedLT.induction generalizing F with
  | ind m ih =>
    by_cases hall : ∀ p, Correct F p
    · exact ⟨⟨F,hall⟩,fun _ _ => rfl,fun _ _ => rfl⟩
    let S := Finset.univ.filter (fun p => ¬ Correct F p)
    have hs : S.Nonempty := by
      obtain ⟨p,hp⟩ := not_forall.mp hall
      exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
    let k := S.max' hs
    have hk' : ¬ Correct F k := (Finset.mem_filter.mp (Finset.max'_mem S hs)).2
    have hk : k < m := lt_of_not_ge fun hkm => hk' (h k hkm)
    have ht : T k := Classical.byContradiction fun ht => hk' (hF k ht)
    have hprev (q : Word n r D) (hq : k < q) : Correct F q := by
      by_contra hq'
      exact hq.not_ge (Finset.le_max' S q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq'⟩))
    obtain ⟨G,hG,he⟩ := patch (compatibleRows n r D) k F hprev
    let J : Family n r D := fun q => if k ≤ q then G q else F q
    have hJ (q : Word n r D) (hq : k ≤ q) : Correct J q :=
      (hG q hq).agree (fun a ha => ite_eq_left (hq.trans ha))
    have hJF (q : Word n r D) (hq : ¬T q) : J q = F q := by
      by_cases e : k ≤ q
      · rw [show J q = G q from ite_eq_left e,he q (lt_of_le_of_ne e (by rintro rfl; contradiction))]
      exact ite_eq_right e
    have hsJ (q : Word n r D) (hq : ¬T q) : Correct J q := by
      intro i j hp
      have hr : Res J q i j = Res F q i j := Finset.sum_congr rfl fun a ha =>
        hJF a (fun t => hq (hT q a i j hp ha t))
      rw [hr]
      exact hF q hq i j hp
    obtain ⟨U,hU,hU'⟩ := ih k hk J hJ hsJ
    refine ⟨U,fun q hq => ?_,fun q hq => (hU' q hq).trans (hJF q hq)⟩
    rw [hU q (hk.le.trans hq),show J q = G q from ite_eq_left (hk.le.trans hq),he q (hk.trans_le hq)]


def Bounded (F : Family (n+2) r D) (m : Word (n+2) r D) : Prop :=
  ∀ q, m.orbit < q.orbit → F q = 0

def First (F : Family (n+2) r D) : Prop := ∀ q, q.x 0 = 0 → F q = 0

theorem triangular_restricted (m : Word (n+2) r D) (P : CRT.Ring (n+2))
    (hp : ∀ i j, m.Pivot i j → X j - X i ∣ P) :
    ∃ F : Family (n+2) r D, F ∈ space (n+2) r D ∧ F m = P ∧
      (∀ q, m < q → F q = 0) ∧ Bounded F m ∧ (m.x 0 ≠ 0 → First F) := by
  let T (q : Word (n+2) r D) := q.orbit ≤ m.orbit ∧ (q.x 0 = 0 → m.x 0 = 0)
  have hT (a q : Word (n+2) r D) (i j) (ha : a.Pivot i j) (hq : q ∈ a.Row i j)
      (h : T q) : T a := ⟨(orbit_le ha hq).trans h.1, h.2 ∘ first_zero ha hq⟩
  let U : Family (n+2) r D := Pi.single m P
  have he (q : Word (n+2) r D) (hq : m < q) : U q = 0 := by simp [U,hq.ne']
  have h (q : Word (n+2) r D) (hq : m ≤ q) : Correct U q := by
    intro i j hp'
    rcases eq_or_lt_of_le hq with rfl|hl
    · simpa only [Res,U,Pi.single_apply,Finset.sum_ite_eq',self_mem_row,ite_true] using hp i j hp'
    have hr : Res U q i j = 0 := Finset.sum_eq_zero fun a ha =>
      he a (hl.trans_le (Row.le ha hp'))
    rw [hr]; exact dvd_zero _
  have hU (q : Word (n+2) r D) (hq : ¬T q) : U q = 0 := by
    have hne : q ≠ m := by rintro rfl; exact hq ⟨le_rfl,id⟩
    simp [U,hne]
  have hc (q : Word (n+2) r D) (hq : ¬T q) : Correct U q := by
    intro i j hp'
    have he : Res U q i j = 0 := Finset.sum_eq_zero fun a ha =>
      hU a (fun t => hq (hT q a i j hp' ha t))
    rw [he]; exact dvd_zero _
  obtain ⟨F,hF,hF'⟩ := complete_restricted T hT m U h hc
  have hz (q) (hq : ¬T q) := (hF' q hq).trans (hU q hq)
  exact ⟨F,F.property,(hF m le_rfl).trans (by simp [U]),fun q hq =>
    (hF q hq.le).trans (he q hq),fun q hq => hz q (fun t => hq.not_ge t.1),
    fun hm q hq => hz q (fun t => hm (t.2 hq))⟩


variable {m q : Word (n+2) r D} {F : Family (n+2) r D}

theorem complete_orbit (m : Word (n+2) r D) (F : Family (n+2) r D)
    (h : ∀ q, m.orbit ≤ q.orbit → Correct F q) :
    ∃ G : Family (n+2) r D, G ∈ space (n+2) r D ∧
      ∀ q, m.orbit ≤ q.orbit → G q = F q := by
  let T (q : Word (n+2) r D) := q.orbit < m.orbit
  obtain ⟨G,_,hG⟩ := complete_restricted T
    (fun a q _ _ hp hq t => lt_of_le_of_lt (orbit_le hp hq) t) m.orbit F
    (fun q hq => h q (hq.trans q.le_orbit)) (fun q hq => h q (le_of_not_gt hq))
  exact ⟨G,G.property,fun q hq => hG q hq.not_gt⟩

theorem Bounded.sw (h : Bounded F m) : Bounded F m.sw := by
  simpa only [Bounded,orbit_sw] using h

theorem Bounded.outer_dvd (h : Bounded F m) (hf : F ∈ space (n+2) r D)
    {i j : Fin (n+2)} (hp : m.Pivot i j) (ho : Outside i j) : X j - X i ∣ F m := by
  have he : Res F m i j = F m := Finset.sum_eq_single_of_mem m (m.self_mem_row i j)
    (fun q hq hne => h q (ho.orbit_lt hp hq hne.symm))
  rw [←he]
  exact hf _ _ _ hp

theorem Bounded.all_dvd (h : Bounded F m) (hf : F ∈ space (n+2) r D)
    (hn : ¬m.Pivot 0 1) (i j) (hp : m.Pivot i j) : X j - X i ∣ F m := by
  apply h.outer_dvd hf hp
  constructor
  · by_contra! e
    obtain ⟨rfl,rfl⟩ := e
    contradiction
  · by_contra! e
    obtain ⟨rfl,rfl⟩ := e
    exact hn ((m.pivot_comm _ _).mp hp)

theorem not_pivot_first_pos (h : ¬m.Pivot 0 1) (hsmall : m ≤ m.sw) :
    m.x 0 ≠ 0 := by
  intro hz
  have hx : m.x 1 = 0 := by
    by_contra h'
    have ht : m.sw.height 1 < m.height 1 := height_strict (by simpa [hz] using Fin.pos_of_ne_zero h')
    apply hsmall.not_gt
    refine lt_iff.mpr (.inl ⟨1,ht,?_⟩)
    intro k hk
    by_cases h0 : k = 0
    · simp [h0,height]
    by_cases h1 : k = 1
    · rw [h1]; exact ht
    exact absurd (show m.x k = m.sw.x k by simp [flip_of_ne h0 h1]) (height_x.mp hk).ne
  apply h
  refine pivot_first.mpr (.inl ⟨hz.trans hx.symm,?_⟩)
  by_contra! hl
  have hxe : m.sw.x = m.x := by
    funext k
    by_cases h0 : k = 0
    · simp [h0,hz,hx]
    by_cases h1 : k = 1
    · simp [h1,hz,hx]
    simp [flip_of_ne h0 h1]
  apply hsmall.not_gt
  refine lt_iff.mpr (.inr ⟨hxe,0,by simp [hl],?_⟩)
  intro k hk
  simp [height,hx] at hk

end IsoComm.Chart.Word

