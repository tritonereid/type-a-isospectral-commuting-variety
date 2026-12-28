import Proof.PivotArc

/-!
# The leading pair bound

For a minimal x-exponent and a lexicographically maximal colour exponent
in the first column, the y-coefficient is divisible by the difference of
the y-variables to the power given by any cut in the colours.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Chart

namespace Pivot

variable {n r d : ℕ} {P : PolyR n r} {i j : Fin n} {v : ℕ} {q m : Exp n r}

/-- A two-sided lower bound on x-exponents with the exterior data fixed. -/
def XMinimal (P : PolyR n r) (m : Exp n r) (i j : Fin n) (v : ℕ) : Prop :=
  ∀ q ∈ P.support,
    (∀ k, k ≠ i → k ≠ j → q (xVar k) = m (xVar k)) →
    (∀ a k, k ≠ i → k ≠ j → q (gVar a k) = m (gVar a k)) →
    q (xVar i) + q (xVar j) = m (xVar i) + m (xVar j) →
    m (xVar i) ≤ q (xVar i) ∧ v ≤ q (xVar j)

/-- Leading in the first column once the x-exponents are fixed. -/
def GLex (P : PolyR n r) (m : Exp n r) (i j : Fin n) : Prop :=
  ∀ q ∈ P.support, (∀ k, q (xVar k) = m (xVar k)) →
    (∀ a k, k ≠ i → k ≠ j → q (gVar a k) = m (gVar a k)) →
    ∀ c, (∀ a < c, q (gVar a i) = m (gVar a i)) → q (gVar c i) ≤ m (gVar c i)

theorem XMinimal.shift (h : XMinimal P m i j v) (β : Fin n →₀ ℕ) :
    XMinimal (shiftY i j P) (withY m β) i j v := by
  intro q hq hx hg hsum
  obtain ⟨δ,hδ⟩ := shiftY_source hq
  simpa only [xVar, withY_x] using h _ hδ
    (by simpa only [xVar,withY_x] using hx)
    (by simpa only [gVar,withY_g] using hg)
    (by simpa only [xVar,withY_x] using hsum)

theorem GLex.shift (h : GLex P m i j) (β : Fin n →₀ ℕ) :
    GLex (shiftY i j P) (withY m β) i j := by
  intro q hq hx hg
  obtain ⟨δ,hδ⟩ := shiftY_source hq
  simpa only [gVar,withY_g] using h _ hδ
    (by simpa only [xVar,withY_x] using hx)
    (by simpa only [gVar,withY_g] using hg)

theorem degree_shift (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => d))
    (hq : q ∈ (shiftY i j P).support) (k : Fin n) : (∑ a, q (gVar a k)) = d := by
  obtain ⟨δ,hδ⟩ := shiftY_source hq
  have h := congrFun (hw (mem_support_iff.mp hδ)) k
  rw [col_degree] at h
  simpa only [gVar,withY_g] using h

theorem same_x (hc : q.mapDomain (colour i j) = m.mapDomain (colour i j))
    (k : Fin n) (hi : k ≠ i) (hj : k ≠ j) : q (xVar k) = m (xVar k) := by
  rw [← colour_x i j q hi hj, hc, colour_x i j m hi hj]

theorem same_g (hc : q.mapDomain (colour i j) = m.mapDomain (colour i j))
    (a : Fin r) (k : Fin n) (hi : k ≠ i) (hj : k ≠ j) :
    q (gVar a k) = m (gVar a k) := by
  rw [← colour_g i j q a hi hj, hc, colour_g i j m a hi hj]

theorem same_sum (h : i ≠ j) (hc : q.mapDomain (colour i j) = m.mapDomain (colour i j)) :
    q (xVar i) + q (xVar j) = m (xVar i) + m (xVar j) := by
  rw [← colour_x_pair i j h q, hc, colour_x_pair i j h m]

theorem XMinimal.same (hmin : XMinimal P m i j v) (h : i ≠ j) (hq : q ∈ P.support)
    (hc : q.mapDomain (colour i j) = m.mapDomain (colour i j)) :
    m (xVar i) ≤ q (xVar i) ∧ v ≤ q (xVar j) :=
  hmin _ hq (same_x hc) (same_g hc) (same_sum h hc)

theorem isolated (h : i ≠ j) (hmin : XMinimal P m i j v) (hlex : GLex P m i j)
    (c : Fin r) (hq : q ∈ P.support)
    (hdeg : (∑ a, q (gVar a i)) = ∑ a, m (gVar a i))
    (hc : q.mapDomain (colour i j) = m.mapDomain (colour i j))
    (hmark : ∀ s, (cut i j c h).marked s → m s ≤ q s) : q = m := by
  have hx (k : Fin n) : q (xVar k) = m (xVar k) := by
    have hj := hmark (xVar j) (by simp [cut,marked,xVar])
    have hi := (hmin.same h hq hc).1
    have hs := same_sum h hc
    by_cases e : k = i
    · subst k; omega
    by_cases f : k = j
    · subst k; omega
    exact same_x hc k e f
  have hs (a : Fin r) :
      q (gVar a i) + q (gVar a j) = m (gVar a i) + m (gVar a j) := by
    rw [← colour_g_pair i j h q, hc, colour_g_pair i j h m]
  have hl := hlex q hq hx (same_g hc)
  have hlo (a : Fin r) : a < c → q (gVar a i) = m (gVar a i) := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro ha
      apply le_antisymm (hl a (fun b hb => ih b hb (hb.trans ha)))
      exact hmark _ (by simp [cut,marked,gVar,ha])
  have hle (a : Fin r) : q (gVar a i) ≤ m (gVar a i) := by
    rcases lt_trichotomy a c with ha | rfl | ha
    · exact (hlo a ha).le
    · exact hl _ hlo
    · have hj := hmark (gVar a j) (by simp [cut,marked,gVar,ha])
      have := hs a
      omega
  have he (a : Fin r) : q (gVar a i) = m (gVar a i) :=
    (Finset.sum_eq_sum_iff_of_le (fun a _ => hle a)).mp hdeg a (Finset.mem_univ _)
  ext (⟨a,k⟩|k|k)
  · by_cases e : k = i
    · subst k; exact he a
    by_cases f : k = j
    · subst k
      have := hs a
      rw [he] at this
      exact add_left_cancel this
    exact same_g hc a k e f
  · exact hx k
  · change q (yVar k) = m (yVar k)
    rw [← colour_y i j q, hc, colour_y]

theorem raw_bound (hp : AtPair i j d P)
    (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => d)) (h : i ≠ j)
    (hm : m ∈ (shiftY i j P).support) (hmin : XMinimal (shiftY i j P) m i j v)
    (hlex : GLex (shiftY i j P) m i j) (c : Fin r) :
    (∑ a : Fin r with a ≤ c, m (gVar a j)) -
      (∑ a : Fin r with a < c, m (gVar a i)) - (m (xVar j) - v) ≤ m (yVar j) := by
  have hord := (cut i j c h).stripped_order (weight i j c) _ _ (xVar j) v
    (by simp [cut,marked,xVar]) (by simp [weight,xVar]) (x_nonzero i j c h)
    (arc_div i j c h hp) hm
    (fun _ hq hc => (hmin.same h hq hc).2)
    (fun _ hq hc => isolated h hmin hlex c hq
      ((degree_shift hw hq i).trans (degree_shift hw hm i).symm) hc.symm)
  rw [head_weight] at hord
  have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun a => a ≤ c) (fun a => m (gVar a j))
  simp only [not_le, degree_shift hw hm j] at hs
  omega

end Pivot

/-- **Pivot divisibility** in the polynomial ring of y-variables, for any
cut in the colour order. The x-exponent of the second column is measured
from the common lower bound `v` on this pair. -/
theorem AtPair.pivot {n r d : ℕ} {P : PolyR n r}
    (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => d))
    (i j : Fin n) (hij : i ≠ j) (hp : AtPair i j d P) (m : VarsR n r →₀ ℕ) (v : ℕ)
    (hmin : ∀ q ∈ P.support,
      (∀ k, k ≠ i → k ≠ j → q (xVar k) = m (xVar k)) →
      (∀ a k, k ≠ i → k ≠ j → q (.inl (a,k)) = m (.inl (a,k))) →
      q (xVar i) + q (xVar j) = m (xVar i) + m (xVar j) →
      m (xVar i) ≤ q (xVar i) ∧ v ≤ q (xVar j))
    (hlex : ∀ q ∈ P.support,
      (∀ k, q (xVar k) = m (xVar k)) →
      (∀ a k, k ≠ i → k ≠ j → q (.inl (a,k)) = m (.inl (a,k))) →
      ∀ c, (∀ a < c, q (.inl (a,i)) = m (.inl (a,i))) →
        q (.inl (c,i)) ≤ m (.inl (c,i)))
    (c : Fin r) :
    (X j - X i) ^ ((∑ a : Fin r with a ≤ c, m (.inl (a,j))) -
      (∑ a : Fin r with a < c, m (.inl (a,i))) - (m (xVar j) - v)) ∣ yCoeff m P := by
  let e := (∑ a : Fin r with a ≤ c, m (.inl (a,j))) -
    (∑ a : Fin r with a < c, m (.inl (a,i))) - (m (xVar j) - v)
  have hd : X j ^ e ∣ plusY i j (yCoeff m P) := by
    apply IsoComm.X_pow_dvd_of_support
    intro β hβ
    rw [← yCoeff_shiftY, mem_support_iff, coeff_yCoeff] at hβ
    have hr := Pivot.raw_bound hp hw hij (mem_support_iff.mpr hβ)
      (Pivot.XMinimal.shift hmin β) (Pivot.GLex.shift hlex β) c
    simpa only [e,gVar,xVar,yVar,withY_x,withY_g,withY_y] using hr
  have := map_dvd (minusY i j) hd
  simpa only [map_pow, minusY_X, ↓reduceIte, minus_plus hij] using this

theorem PairDivisible.pivot {n r d : ℕ} {P : PolyR n r}
    (hp : PairDivisible d P)
    (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => d))
    (i j : Fin n) (hij : i ≠ j) (m : VarsR n r →₀ ℕ) (v : ℕ)
    (hmin : ∀ q ∈ P.support,
      (∀ k, k ≠ i → k ≠ j → q (xVar k) = m (xVar k)) →
      (∀ a k, k ≠ i → k ≠ j → q (.inl (a,k)) = m (.inl (a,k))) →
      q (xVar i) + q (xVar j) = m (xVar i) + m (xVar j) →
      m (xVar i) ≤ q (xVar i) ∧ v ≤ q (xVar j))
    (hlex : ∀ q ∈ P.support,
      (∀ k, q (xVar k) = m (xVar k)) →
      (∀ a k, k ≠ i → k ≠ j → q (.inl (a,k)) = m (.inl (a,k))) →
      ∀ c, (∀ a < c, q (.inl (a,i)) = m (.inl (a,i))) →
        q (.inl (c,i)) ≤ m (.inl (c,i)))
    (c : Fin r) :
    (X j - X i) ^ ((∑ a : Fin r with a ≤ c, m (.inl (a,j))) -
      (∑ a : Fin r with a < c, m (.inl (a,i))) - (m (xVar j) - v)) ∣ yCoeff m P :=
  AtPair.pivot hw i j hij (hp i j hij) m v hmin hlex c

end IsoComm.Chart
