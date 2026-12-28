import Proof.RowIntegral

/-!
# Depth criterion indexed by the number of points at the origin

At a prime over the exceptional locus, count exactly how many labelled
points are at the origin. Contract the other columns by one polynomial
inverse. The resulting splitting shortens the depth test at this prime
to the number of points at the origin.
-/

noncomputable section
namespace IsoComm.Chart.Row

open MvPolynomial Acyclic

variable {n r d : ℕ} {a b : Fin r}

open Classical in
def origins (p : Ideal (Coeff n)) : Finset (Fin n) :=
  Finset.univ.filter (fun j => first j ∈ p ∧ second j ∈ p)

@[simp] lemma mem_origins {p : Ideal (Coeff n)} {j : Fin n} :
    j ∈ origins p ↔ first j ∈ p ∧ second j ∈ p := by
  simp [origins]

def countOrigins (p : Ideal (Coeff n)) := (origins p).card

lemma monotone_countOrigins : Monotone (countOrigins (n := n)) := by
  intro p p' h
  apply Finset.card_le_card
  intro j hj
  exact mem_origins.mpr ⟨h (mem_origins.mp hj).1,h (mem_origins.mp hj).2⟩

lemma countOrigins_pos (p : Ideal (Coeff n)) [p.IsPrime] :
    0 < countOrigins p ↔ originUnion n ≤ p := by
  rw [countOrigins, Finset.card_pos, originUnion_le_iff]
  simp [Finset.Nonempty]

lemma exists_line (p : Ideal (Coeff n)) [hp : p.IsPrime] :
    ∃ t : Coeff n, ∀ j, j ∉ origins p → line t j ∉ p := by
  let bad (j : Fin n) := {c : ℂ | j ∉ origins p ∧ line (C c) j ∈ p}
  have hsmall (j : Fin n) : (bad j).Subsingleton := by
    intro c hc b hb
    by_contra hcb
    have hd : C (c-b) * second j ∈ p := by
      have hsub := p.sub_mem hc.2 hb.2
      rw [map_sub, sub_mul]
      simpa only [line, add_sub_add_left_eq_sub] using hsub
    have hs : second j ∈ p := (hp.mem_or_mem hd).resolve_left fun hm =>
      hp.ne_top (p.eq_top_of_isUnit_mem hm ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hcb)).map C))
    have hf : first j ∈ p := by
      have := p.sub_mem hc.2 (p.mul_mem_left (C c) hs)
      rwa [line, add_sub_cancel_right] at this
    exact hc.1 (mem_origins.mpr ⟨hf,hs⟩)
  obtain ⟨c,hc⟩ := (Set.finite_iUnion (fun j => (hsmall j).finite)).exists_notMem
  exact ⟨C c, fun j hj h => hc (Set.mem_iUnion.mpr ⟨j,hj,h⟩)⟩

theorem exists_contraction (p : Ideal (Coeff n)) [hp : p.IsPrime] :
    ∃ H : Contraction n, H.D ∉ p ∧ H.annihilates (origins p) := by
  obtain ⟨t,ht⟩ := exists_line p
  let S := (origins p)ᶜ
  obtain ⟨U,hu,he⟩ := (mult_line t).cofactor S
  refine ⟨⟨t,∏ i ∈ S, line t i,U,hu⟩,?_,?_⟩
  · intro h
    change (∏ i ∈ S, line t i) ∈ p at h
    obtain ⟨j,hj,hm⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact ht j (Finset.mem_compl.mp hj) hm
  · intro j hj
    change (∏ i ∈ S, line t i) - C 1 * (line t j * U j) = 0
    rw [he, Finset.prod_eq_zero (f := fun i => line t i - line t j)
      (show j ∈ S from Finset.mem_compl.mpr hj) (sub_self _), sub_zero, map_one, one_mul, sub_self]

/-- A split image from degree t onwards at a prime with t origin labels. -/
theorem split_products (p : Ideal (Coeff n)) [p.IsPrime] (d : ℕ) (hab : a ≠ b)
    (q : ℕ) (hq : countOrigins p ≤ q) :
    SplitAt p ((products n d a b).differential q) := by
  obtain ⟨H,hd,h⟩ := exists_contraction p
  exact H.splitAt p hd d hab q (origins p) hq h

/-- The variable local-depth test suffices for the whole complex. -/
theorem products_acyclic_profile (n d : ℕ) (hab : a ≠ b)
    (hdepth : ∀ q, Profile (originUnion n) countOrigins q
      (ModuleCat.of _ (generated n (r+q) d))) :
    Conclusion (products n d a b).K (products n d a b).differential (originUnion n)
      (Profile (originUnion n) countOrigins) := by
  let F := products n d a b
  apply acyclic_split F.K F.differential monotone_countOrigins F.comp F.finite
    (exactOff_originUnion n d hab)
  · intro q p hp h
    exact le_trans (hdepth q p h)
      (depth_retract _ _ _ (localized_retract p.primeCompl _ _ (retraction_inclusion n d a b q)))
  · intro p hp _ q hq
    exact split_products p d hab q hq

/-- A uniform sufficient bound on the spans of determinant products. -/
def OriginDepth (n r d : ℕ) : Prop :=
  ∀ (p : Ideal (Coeff n)) [p.IsPrime], 0 < countOrigins p →
    ((countOrigins p + 1 : ℕ) : ℕ∞) ≤ localDepth p (generated n r d)

theorem products_acyclic_origins (n d : ℕ) (hab : a ≠ b)
    (hdepth : ∀ q, OriginDepth n (r+q) d) :
    Conclusion (products n d a b).K (products n d a b).differential (originUnion n)
      (Profile (originUnion n) countOrigins) := by
  apply products_acyclic_profile n d hab
  intro q p hp h
  refine le_trans ?_ (hdepth q p ((countOrigins_pos p).mpr h))
  apply ENat.natCast_le_natCast.mpr
  split <;> omega

end IsoComm.Chart.Row
