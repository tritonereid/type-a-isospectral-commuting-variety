import Proof.StairPatch

/-!
# Completion in the polarized coefficient space
-/
noncomputable section
namespace IsoComm.Chart.Stair.ModulePath

open MvPolynomial Equiv
variable {n m d : ℕ} {P Q : PolyR n m} {a b : Idx n m} {i j : Fin n}


lemma Space.ext (hs : Space d P) (ht : Space d Q)
    (he : ∀ z, slice z P = slice z Q) : P = Q := by
  apply sub_eq_zero.mp
  exact (hs.sub ht).eq_zero (fun z => by rw [slice_sub,he z,sub_self])

lemma PartialAll.pair {K : Idx n m → Prop} (hp : PartialAll d K P)
    (hs : Space d P) (h : ∀ z, K z) : PairDivisible d P := by
  have ht (i j : Fin n) (hij : i < j) : Along i j d P := by
    obtain ⟨Q,hq,hu,hv⟩ := hp i j hij
    rwa [← hq.ext hs (fun z => hv z (h z))]
  intro i j hij
  rcases hij.lt_or_gt with h|h
  · exact (ht _ _ h).2.1
  exact (ht _ _ h).2.2

lemma prior_index (a : Idx n m) :
    (∀ z, Above a z) ∨ ∃ b, Lower b a ∧ ∀ z, Lower b z → Above a z := by
  classical
  let S := (lower_finite a).toFinset
  have he (z) : z ∈ S ↔ Lower z a := Set.Finite.mem_toFinset _
  rcases S.eq_empty_or_nonempty with h|h
  · exact .inl fun z hz => by simpa [h] using (he z).mpr hz
  obtain ⟨b,hb,hl⟩ := largest h
  right
  refine ⟨b,(he b).mp hb,?_⟩
  intro z hz hza
  have hne : z ≠ b := by rintro rfl;exact irrefl _ hz
  exact irrefl _ (hz.trans (hl z ((he z).mpr hza) hne))

theorem Clusters.complete (h : Clusters n m d) (hs : Space d P)
    (hp : PartialAll d (Above a) P) :
    ∃ Q, Space d Q ∧ PairDivisible d Q ∧ ∀ z, Above a z → slice z Q = slice z P := by
  induction a using (lower_wf n m).induction generalizing P with
  | h a ih =>
    rcases prior_index a with h₀|⟨b,hb,hb'⟩
    · exact ⟨P,hs,hp.pair hs h₀,fun _ _ => rfl⟩
    obtain ⟨R,hr,hg,he⟩ := h.patch hs (hp.mono hb')
    obtain ⟨Q,hq,hu,hv⟩ := ih b hb hr hg
    refine ⟨Q,hq,hu,fun z hz => ?_⟩
    have hzb : Above b z := fun h => hz (h.trans hb)
    exact (hv z hzb).trans (he z (hzb.strict (fun e => hz (e.symm ▸ hb))))

theorem Clusters.sharp (h : Clusters n m d) (ha : Balanced d a) : Sharp d a := by
  let p := factor (blockers a.1 a.2) a.2
  have hs := Space.term ha p
  have hp : PartialAll d (Above a) (rename yVar p * mon a.2 a.1) := by
    intro i j hij
    obtain ⟨R,hr,hl,he,hg⟩ := h.one ha hij p (factor_edge a hij)
    refine ⟨R,hr,hg,fun z hz => ?_⟩
    rw [slice_term]
    split
    · next h => rwa [h]
    · next h => exact hl.zero (hz.strict h)
  obtain ⟨Q,hq,hu,hv⟩ := h.complete hs hp
  refine ⟨Q,hq,leading_of_slice ?_,?_,hu⟩
  · intro z hz
    have hza : Above a z := fun h' => irrefl _ (h'.trans hz)
    rw [hv z hza,slice_term,ite_eq_right (show z ≠ a from by rintro rfl; exact irrefl _ hz)]
  rw [hv a (irrefl _),slice_term,ite_eq_left rfl]

end IsoComm.Chart.Stair.ModulePath
