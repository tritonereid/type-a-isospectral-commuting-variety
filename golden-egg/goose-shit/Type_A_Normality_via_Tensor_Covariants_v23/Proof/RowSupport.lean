import Proof.RowMix

/-!
# Explicit support of the positive homology of the row complex

The standard Euler homotopy and a polynomial change of rows show that every
positive class is killed by the nd-th power of each product ∏ⱼ (xⱼ+t·yⱼ).
Thus positive homology is supported where at least one ordered point is the
origin. No depth or flatness assumption is used in this calculation.
-/

noncomputable section
namespace IsoComm.Chart.Row
open MvPolynomial

variable {n r q d : ℕ} {u : Fin q → Fin r} {a b : Fin r}

lemma next_injective (hu : Function.Injective u) : Function.Injective (nextSlots u) := by
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp
  · simp [Ne.symm (Fin.castSucc_ne_last _)]
  · simp [Fin.castSucc_ne_last]
  · simp [hu.eq_iff]

lemma next_ne (h : ∀ i, u i ≠ a) (i : Fin (q+1)) : nextSlots u i ≠ a.castSucc := by
  cases i using Fin.lastCases with
  | last => rw [next_last]; exact Ne.symm (Fin.castSucc_ne_last _)
  | cast i => rw [next_cast]; exact (Fin.castSucc_injective r).ne (h i)

/-- A primitive with a single explicit cleared denominator. -/
theorem primitive (t : Coeff n) (hab : a ≠ b) (hu : Function.Injective u)
    (ha : ∀ i, u i ≠ a) (hb : ∀ i, u i ≠ b)
    {P : PolyR n (r+1)} (hp : Form d (nextSlots u) P) (hz : subst (relation a b) P = 0) :
    ∃ H : PolyR n (r+2), Form d (nextSlots (nextSlots u)) H ∧
      subst (relation a.castSucc b.castSucc) H = denominator t ^ (n*d) • P := by
  obtain ⟨W,hw,he⟩ := inverse_line t
  let M := backward t W
  let Q := subst (M.rows a.castSucc b.castSucc) P
  have hQ : Form d (nextSlots u) Q :=
    M.form (backward_admissible _ hw) hp (next_ne ha) (next_ne hb)
  have h0 : subst (close a) Q = 0 := by
    unfold Q M
    rw [← backward_relation _ he hab, hz, map_zero]
  obtain ⟨H,hH,hH'⟩ := exact_ordinary (next_injective hu) (next_ne ha) (Nat.succ_pos _)
    (hQ.cycle_of_close ha h0)
  refine ⟨_, (forward t).form (forward_admissible _) hH
    (next_ne (next_ne ha)) (next_ne (next_ne hb)), ?_⟩
  rw [forward_close, hH']
  unfold Q M
  rw [forward_backward _ he ((Fin.castSucc_injective r).ne hab), dilate_generated _ hp.generated,
    smul_eq, map_pow]

/-- All positive homology classes of the determinant complex are killed by
these polynomial powers. -/
theorem killed (t : Coeff n) (hab : a ≠ b) (q : ℕ)
    (P : (products n d a b).K (q+1)) (hz : (products n d a b).differential q P = 0) :
    denominator t ^ (n*d) • P ∈ LinearMap.range ((products n d a b).differential (q+1)) := by
  have hp : Form d (nextSlots (Fin.natAdd r : Fin q → Fin (r+q))) P.val := by
    rw [next_natAdd]
    exact ⟨P.property.1, P.property.2.1, P.property.2.2⟩
  have hz' : subst (relation (a.castAdd q) (b.castAdd q)) P.val = 0 :=
    congrArg Subtype.val hz
  obtain ⟨H,hH,hH'⟩ := primitive t ((Fin.castAdd_injective r q).ne hab)
    (Fin.natAdd_injective q r) (fun i => (base_ne_aux a i).symm)
    (fun i => (base_ne_aux b i).symm) hp hz'
  rw [next_natAdd, next_natAdd] at hH
  exact ⟨⟨H, hH.generated, hH.linear, hH.alt⟩, Subtype.ext hH'⟩

/-- Vanishing set of all products of local linear coordinates. -/
def originUnion (n : ℕ) : Ideal (Coeff n) := Ideal.span (Set.range (denominator (n := n)))

theorem exactOff_originUnion (n d : ℕ) (hab : a ≠ b) :
    IsoComm.Acyclic.ExactOff (products n d a b).K (products n d a b).differential
      (originUnion n) := by
  intro q P hz c hc
  let J := (LinearMap.range ((products n d a b).differential (q+1))).colon
    ({P} : Set ((products n d a b).K (q+1)))
  have hle : originUnion n ≤ J.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact ⟨n*d, Submodule.mem_colon_singleton.mpr (killed t hab q P hz)⟩
  obtain ⟨k,hk⟩ := hle hc
  exact ⟨k, Submodule.mem_colon_singleton.mp hk⟩


/-- The exceptional ideal describes the union, over all labels, of the
two-coordinate origin conditions. -/
theorem originUnion_le_iff (p : Ideal (Coeff n)) [hp : p.IsPrime] :
    originUnion n ≤ p ↔ ∃ j : Fin n, first j ∈ p ∧ second j ∈ p := by
  constructor
  · intro h
    by_contra hnone
    let bad (j : Fin n) := {c : ℂ | line (C c) j ∈ p}
    have hsmall (j : Fin n) : (bad j).Subsingleton := by
      intro c hc b hb
      by_contra hcb
      have hd : C (c-b) * second j ∈ p := by
        have hsub := p.sub_mem (show line (C c) j ∈ p from hc) (show line (C b) j ∈ p from hb)
        rw [map_sub, sub_mul]
        simpa only [line, add_sub_add_left_eq_sub] using hsub
      have hs : second j ∈ p := (hp.mem_or_mem hd).resolve_left fun hm =>
        hp.ne_top (p.eq_top_of_isUnit_mem hm ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hcb)).map C))
      have hf : first j ∈ p := by
        have := p.sub_mem (show line (C c) j ∈ p from hc) (p.mul_mem_left (C c) hs)
        rwa [line, add_sub_cancel_right] at this
      exact hnone ⟨j,hf,hs⟩
    obtain ⟨c,hc⟩ := (Set.finite_iUnion (fun j => (hsmall j).finite)).exists_notMem
    have hm : denominator (n := n) (C c) ∈ p :=
      h (Ideal.subset_span (Set.mem_range_self _))
    obtain ⟨j,_,hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
    exact hc (Set.mem_iUnion.mpr ⟨j,hj⟩)
  · rintro ⟨j,hx,hy⟩
    apply Ideal.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact Ideal.IsPrime.prod_mem_iff.mpr ⟨j, Finset.mem_univ _, p.add_mem hx (p.mul_mem_left t hy)⟩

end IsoComm.Chart.Row
