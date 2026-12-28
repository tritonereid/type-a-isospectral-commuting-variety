import Proof.StairWall
import Proof.StairExtra

/-!
# Leading terms on a reflection orbit

Outside the first pair the two labellings preserve all relevant
height comparisons. On the first pair one extra derivative removes
the opposite endpoint.
-/
noncomputable section
namespace IsoComm.Chart.Stair.ModulePath

open MvPolynomial Equiv Word
variable {n m d k : ℕ} {P Q : PolyR (n+2) m} {a b z : Idx (n+2) m}
  {x y : Fin (n+2) → ℕ} {i j : Fin (n+2)}

lemma flip_before (h : Before x y) (ho : Outside i j)
    (he : ∀ k, k ≠ i → k ≠ j → y k = x k) :
    Before (x ∘ flip n) (y ∘ flip n) := by
  obtain ⟨u,hu,hl⟩ := h
  have hne (k) (hk : x k ≠ y k) : k = i ∨ k = j :=
    or_iff_not_imp_left.mpr fun hi => by_contra fun hj => hk (he k hi hj).symm
  have hu' := ht_lt.mp hu
  refine ⟨flip n u,ht_lt.mpr (by simpa using hu'),?_⟩
  intro k hk
  let t := flip n k
  rw [ht_lt] at hk
  have ht : y t < x t := hk
  have ho' : Outside t u := by
    have h₁ := hne u hu'.ne
    have h₂ := hne t ht.ne'
    have htu : t ≠ u := by rintro rfl; omega
    unfold Outside at *
    grind
  have hc := hl t (ht_lt.mpr ht)
  rw [Stair.ht,Stair.ht,encoded_lt] at hc
  rw [Stair.ht,Stair.ht,encoded_lt]
  simp only [Function.comp_apply,Word.flip_flip]
  exact hc.imp_right (fun h => ⟨h.1,by simpa [t] using ho'.flip_lt.mpr h.2⟩)

lemma Bound.outer (h : Bound a P) (ha : a.1 1 ≤ a.1 0) (ho : Outside i j)
    (hz : slice z P ≠ 0) (hne : z ≠ a) (he : fuse i j a = fuse i j z) :
    Lower z a := by
  rcases lt_or_ge (z.1 0) (z.1 1) with hz'|hz'
  · left
    by_contra hn
    have hs : a.1 ≠ z.1 := fun e => hz'.not_ge (e ▸ ha)
    have hb : Before a.1 z.1 := by_contra fun g => hs (before_total g hn)
    have hf := flip_before hb ho (fun k h k' => (fuse_outside he h k').1)
    apply h.not_before hz
    rw [low,ite_eq_left hz',exchange_fst]
    rcases ha.lt_or_eq with h|h
    · exact (exchange_before h).trans hf
    rwa [exchange_eq h.symm] at hf
  exact h.lower hz hz' hne

lemma Bound.first (h : Bound a P) (ha : a.1 1 ≤ a.1 0) (hz : slice z P ≠ 0)
    (hne : z ≠ a) (he : fuse 0 1 a = fuse 0 1 z)
    (hex : a.1 0 ≠ a.1 1 → z.1 0 ≠ a.1 1) : Lower z a := by
  rcases lt_or_ge (z.1 0) (z.1 1) with hlt|hge
  · have hsum := fuse_same (by simp) he
    have hres (k) (h0 : k ≠ 0) (h1 : k ≠ 1) : z.1 k = a.1 k :=
      (fuse_outside he h0 h1).1
    have hb : z.1 1 < a.1 0 := by
      by_contra! hge
      have hstrict : a.1 0 < z.1 1 := by omega
      apply h.not_before hz
      rw [low,ite_eq_left hlt,exchange_fst]
      refine ⟨0,ht_lt.mpr (by simpa using hstrict),?_⟩
      intro k hk
      rw [ht_lt] at hk
      by_cases h0 : k = 0
      · simp only [h0,Function.comp_apply,flip_zero] at hk
        omega
      by_cases h1 : k = 1
      · subst k
        rw [ht,ht,encoded_lt]
        simp only [Function.comp_apply,flip_zero]
        exact .inl (by omega)
      exact (hk.ne (by simp [flip_of_ne h0 h1,hres k h0 h1])).elim
    left
    refine ⟨0,ht_lt.mpr (hlt.trans hb),?_⟩
    intro k hk
    rw [ht_lt] at hk
    by_cases h0 : k = 0
    · subst k;omega
    by_cases h1 : k = 1
    · subst k
      rw [ht,ht,encoded_lt]
      exact .inl hb
    exact (hk.ne (hres k h0 h1).symm).elim
  exact h.lower hz hge hne

end IsoComm.Chart.Stair.ModulePath
