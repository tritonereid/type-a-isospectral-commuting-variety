import Proof.RowEuler

/-!
# Exactness for insertion of an ordinary row

The homotopy acts on each monomial by its degree in the distinguished row
plus the number of alternating arguments. In positive degrees this scalar is
nonzero. Induction on support size gives primitives inside the determinant
span, without any freeness or regularity argument.
-/

noncomputable section
namespace IsoComm.Chart.Row
open MvPolynomial Equiv

variable {n r q d : ℕ} {u : Fin q → Fin r} {a : Fin r} {P : PolyR n r}

lemma close_generated (a : Fin r) {P : PolyR n (r+1)} (hp : Generated d P) :
    Generated d (subst (close a) P) := by
  let E : Expansion (close (n := n) a) Unit :=
    { index := fun i _ => Fin.lastCases (motive := fun _ => Fin r) a id i
      a := fun _ _ => 0
      b := fun _ _ => 0
      c := fun _ _ => 1
      gen := fun _ _ => .one
      eq := fun i _ => by cases i using Fin.lastCases <;> simp }
  exact E.generated hp

theorem Form.close {P : PolyR n (r+1)} (hp : Form d (nextSlots u) P)
    (ha : ∀ i, u i ≠ a) : Form d u (subst (Row.close a) P) where
  generated := close_generated _ hp.generated
  linear i := by
    have he := hp.linear i.castSucc
    rw [next_cast] at he
    rw [← map_add, ← he]
    apply subst_swap
    intro s j
    cases s using Fin.lastCases with
    | last => simp [double, (ha i).symm, Ne.symm (Fin.castSucc_ne_last (u i))]
    | cast k => by_cases h : k = u i <;> simp [double, h, map_ofNat]
  alt i j hij := by
    have he := hp.alt i.castSucc j.castSucc (fun h => hij (Fin.castSucc_inj.mp h))
    rw [next_cast, next_cast] at he
    rw [← map_neg, ← he]
    apply subst_swap
    intro s k
    cases s using Fin.lastCases with
    | last =>
      simp [exchange, swap_apply_of_ne_of_ne (ha i).symm (ha j).symm,
        swap_apply_of_ne_of_ne (Ne.symm (Fin.castSucc_ne_last (u i)))
          (Ne.symm (Fin.castSucc_ne_last (u j)))]
    | cast l => simp [exchange, (Fin.castSucc_injective r).swap_apply]

lemma same_close_exchange (a i : Fin r) (P : PolyR n (r+1)) :
    subst (same a i) (subst (close a) (subst (exchange i.castSucc (Fin.last r)) P)) =
      subst (same a i) (subst (close a) P) := by
  let F := (subst (n := n) (same a i)).comp (subst (close a))
  have he : F.comp (subst (exchange i.castSucc (Fin.last r))) = F := by
    apply MvPolynomial.algHom_ext
    rintro (⟨k,j⟩|z)
    · change F (subst (exchange i.castSucc (Fin.last r)) (v k j)) = F (v k j)
      rw [subst_v]
      by_cases hk : k = i.castSucc
      · subst k; simp [F, exchange, same, ite_self]
      by_cases hz : k = Fin.last r
      · subst k; simp [F, exchange, same, ite_self]
      rw [exchange, swap_apply_of_ne_of_ne hk hz]
    · rw [AlgHom.comp_apply, subst_eig]
  exact DFunLike.congr_fun he P

theorem Form.close_cycle {P : PolyR n (r+1)} (hp : Form d (nextSlots u) P)
    (a : Fin r) (i : Fin q) : subst (same a (u i)) (subst (Row.close a) P) = 0 := by
  have he := hp.alt i.castSucc (Fin.last q) (Fin.castSucc_ne_last i)
  rw [next_cast, next_last] at he
  have h := same_close_exchange a (u i) P
  rw [he, map_neg, map_neg] at h
  exact neg_eq_self.mp h

/-- Kernel of insertion of an ordinary row, in all the alternating slots. -/
structure Cycle (d : ℕ) (u : Fin q → Fin r) (a : Fin r) (P : PolyR n r) : Prop extends Form d u P where
  vanishes : ∀ i, subst (same a (u i)) P = 0

theorem Cycle.sub {Q : PolyR n r} (hp : Cycle d u a P) (hq : Cycle d u a Q) :
    Cycle d u a (P-Q) :=
  ⟨hp.toForm.sub hq.toForm, fun i => by rw [map_sub, hp.vanishes, hq.vanishes, sub_self]⟩

theorem Cycle.smul (c : ℂ) (hp : Cycle d u a P) : Cycle d u a (c • P) :=
  ⟨hp.toForm.smul c, fun i => by rw [map_smul, hp.vanishes, smul_zero]⟩

lemma homogeneous_remainder (a : Fin r) (q : ℕ) (P : PolyR n r)
    (m : VarsR n r →₀ ℕ) (hm : m ∈ P.support) :
    let c : ℂ := (Finsupp.weight (rowWeight a) m : ℂ) + q
    let R := (euler a P + (q : ℂ) • P) - c • P
    R.support.card < P.support.card := by
  dsimp only
  apply Finset.card_lt_card
  have he (s : VarsR n r →₀ ℕ) :
      (euler a P + (q : ℂ) • P -
        ((Finsupp.weight (rowWeight a) m : ℂ) + q) • P).coeff s =
      ((Finsupp.weight (rowWeight a) s : ℂ) - Finsupp.weight (rowWeight a) m) * P.coeff s := by
    rw [AddMonoidAlgebra.coeff_sub, _root_.sub_apply, AddMonoidAlgebra.coeff_add,
      _root_.add_apply, euler_coeff, Algebra.smul_def, Algebra.smul_def,
      algebraMap_eq, coeff_C_mul, coeff_C_mul]
    ring
  refine ⟨?_, ?_⟩
  · intro s hs
    rw [MvPolynomial.mem_support_iff, he] at hs
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hs)
  · intro h
    have h' := MvPolynomial.mem_support_iff.mp (h hm)
    rw [he, sub_self, zero_mul] at h'
    exact h' rfl

/-- Every positive cycle for substitution of a distinguished ordinary row
has a primitive in the same determinant degree. -/
theorem exact_ordinary (hu : Function.Injective u) (ha : ∀ i, u i ≠ a)
    (hq : 0 < q) (hp : Cycle d u a P) :
    ∃ H : PolyR n (r+1), Form d (nextSlots u) H ∧ subst (close a) H = P := by
  induction P using WellFounded.induction (measure (fun Q : PolyR n r => Q.support.card)).wf with
  | h P ih =>
    by_cases h : P = 0
    · exact ⟨0, Form.zero, by rw [map_zero,h]⟩
    obtain ⟨m,hm⟩ := MvPolynomial.exists_coeff_ne_zero h
    let c : ℂ := (Finsupp.weight (rowWeight a) m : ℂ) + q
    have hc : c ≠ 0 := by
      rw [show c = ((Finsupp.weight (rowWeight a) m + q : ℕ) : ℂ) from (Nat.cast_add ..).symm]
      exact Nat.cast_ne_zero.mpr (by omega)
    let H := wedge (Fin.castSucc ∘ u) (Fin.last r) (polar a P)
    have hH : Form d (nextSlots u) H := homotopy_form hp.toForm hu ha
    have hH' : Cycle d u a (subst (close a) H) := ⟨hH.close ha, hH.close_cycle a⟩
    let R := subst (close a) H - c • P
    have hsmall : R.support.card < P.support.card := by
      unfold R H
      rw [homotopy hp.toForm ha hp.vanishes]
      exact homogeneous_remainder a q P m (MvPolynomial.mem_support_iff.mpr hm)
    obtain ⟨Y,hY,hy⟩ := ih R hsmall (hH'.sub (hp.smul c))
    refine ⟨c⁻¹ • (H - Y), (hH.sub hY).smul _, ?_⟩
    rw [map_smul, map_sub, hy]
    unfold R
    rw [sub_sub_cancel, inv_smul_smul₀ hc]


lemma same_of_close (a : Fin r) {P : PolyR n (r+1)} (hc : subst (close a) P = 0) :
    subst (same a.castSucc (Fin.last r)) P = 0 := by
  have he : subst (n := n) (same a.castSucc (Fin.last r)) =
      (subst castRows).comp (subst (close a)) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩|z)
    · change subst (same a.castSucc (Fin.last r)) (v i j) = subst castRows (subst (close a) (v i j))
      cases i using Fin.lastCases <;> simp [same, castRows, Fin.castSucc_ne_last]
    · rw [AlgHom.comp_apply, subst_eig, subst_eig, subst_eig]
  rw [he, AlgHom.comp_apply, hc, map_zero]

lemma exchange_same (a i z : Fin r) (hai : a ≠ i) (haz : a ≠ z) (P : PolyR n r) :
    subst (exchange i z) (subst (same a z) P) =
      subst (same a i) (subst (exchange i z) P) := by
  apply subst_swap
  intro s j
  by_cases hs : s = z
  · subst s
    simp [same, exchange, Equiv.swap_apply_of_ne_of_ne hai haz]
  · have h : Equiv.swap i z s ≠ i := by
      rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]; exact hs
    simp [same, exchange, hs, h]

theorem Form.cycle_of_close {P : PolyR n (r+1)} (hp : Form d (nextSlots u) P)
    (ha : ∀ i, u i ≠ a) (hc : subst (Row.close a) P = 0) :
    Cycle d (nextSlots u) a.castSucc P := by
  refine ⟨hp, fun i => ?_⟩
  cases i using Fin.lastCases with
  | last => rw [next_last]; exact same_of_close _ hc
  | cast i =>
    have h1 := hp.alt i.castSucc (Fin.last q) (Fin.castSucc_ne_last i)
    rw [next_cast, next_last] at h1
    have h2 := exchange_same a.castSucc (u i).castSucc (Fin.last r)
      (fun h => ha i (Fin.castSucc_inj.mp h.symm)) (Fin.castSucc_ne_last a) P
    rw [same_of_close _ hc, map_zero, h1, map_neg] at h2
    rw [next_cast]
    exact neg_eq_zero.mp h2.symm

end IsoComm.Chart.Row
