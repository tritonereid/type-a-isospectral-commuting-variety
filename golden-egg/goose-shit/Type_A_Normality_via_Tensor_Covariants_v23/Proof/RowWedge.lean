import Proof.RowDepth

/-!
# Adding an alternating row

The unnormalized exterior product in one new row is the identity minus the
sum of exchanges with the old rows. This explicit formula permits an Euler
homotopy calculation without dividing by factorials.
-/

noncomputable section
namespace IsoComm.Chart.Row
open Equiv MvPolynomial

variable {n r q d : ℕ} {u : Fin q → Fin r} {z : Fin r} {P Q : PolyR n r}

/-- The degree-d products linear and alternating on the rows indexed by u. -/
structure Form (d : ℕ) (u : Fin q → Fin r) (P : PolyR n r) : Prop where
  generated : Generated d P
  linear : ∀ i, subst (double (u i)) P = P + P
  alt : ∀ i j, i ≠ j → subst (exchange (u i) (u j)) P = -P

theorem Form.zero : Form d u (0 : PolyR n r) := ⟨.zero _, by simp, by simp⟩

theorem Form.sub (hp : Form d u P) (hq : Form d u Q) : Form d u (P-Q) where
  generated := hp.generated.sub hq.generated
  linear i := by rw [map_sub, hp.linear, hq.linear]; abel
  alt i j hij := by rw [map_sub, hp.alt i j hij, hq.alt i j hij]; abel

theorem Form.smul (c : ℂ) (hp : Form d u P) : Form d u (c • P) where
  generated := hp.generated.smul c
  linear i := by rw [map_smul, hp.linear, smul_add]
  alt i j hij := by rw [map_smul, hp.alt i j hij, smul_neg]

lemma exchange_gen (a b : Fin r) (hp : Generated d P) :
    Generated d (subst (exchange a b) P) := by
  let E : Expansion (exchange (n := n) a b) Unit :=
    { index := fun i _ => swap a b i
      a := fun _ _ => 0
      b := fun _ _ => 0
      c := fun _ _ => 1
      gen := fun _ _ => .one
      eq := fun _ _ => by simp [exchange] }
  exact E.generated hp

theorem exchange_comm (a b : Fin r) : exchange (n := n) a b = exchange b a := by
  unfold exchange
  rw [swap_comm]

theorem exchange_self (a b : Fin r) (P : PolyR n r) :
    subst (exchange a b) (subst (exchange a b) P) = P := by
  have he : (subst (n := n) (exchange a b)).comp (subst (exchange a b)) =
      AlgHom.id ℂ (PolyR n r) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩|z)
    · change subst (exchange a b) (subst (exchange a b) (v i j)) = v i j
      simp [exchange]
    · rw [AlgHom.comp_apply, subst_eig, subst_eig]; rfl
  exact DFunLike.congr_fun he P

theorem exchange_three (a b z : Fin r) (hab : a ≠ b) (haz : a ≠ z) (P : PolyR n r) :
    subst (exchange a z) (subst (exchange b z) P) =
      subst (exchange b z) (subst (exchange a b) P) := by
  apply subst_swap
  intro i j
  have he := (swap b z).injective.swap_apply a b i
  rw [swap_apply_of_ne_of_ne hab haz, swap_apply_left] at he
  simp [exchange, he]

theorem double_exchange (a b i : Fin r) (P : PolyR n r) :
    subst (double i) (subst (exchange a b) P) =
      subst (exchange a b) (subst (double (swap a b i)) P) := by
  apply subst_swap
  intro s j
  by_cases h : s = swap a b i
  · subst s; simp [exchange, double, map_ofNat]
  · have h' : swap a b s ≠ i := fun e => h (swap_apply_eq_iff.mp e)
    simp [exchange, double, h, h']

def snoc (u : Fin q → Fin r) (z : Fin r) : Fin (q+1) → Fin r :=
  Fin.snoc (α := fun _ => Fin r) u z

@[simp] lemma snoc_last (u : Fin q → Fin r) (z : Fin r) : snoc u z (Fin.last q) = z :=
  Fin.snoc_last _ _

@[simp] lemma snoc_cast (u : Fin q → Fin r) (z : Fin r) (i : Fin q) :
    snoc u z i.castSucc = u i := Fin.snoc_castSucc _ _ _

def wedge (u : Fin q → Fin r) (z : Fin r) (P : PolyR n r) : PolyR n r :=
  P - ∑ i, subst (exchange (u i) z) P

lemma wedge_exchange (hp : Form d u P) (hu : Function.Injective u) (hz : ∀ i, u i ≠ z)
    (i : Fin q) :
    subst (exchange (u i) z) (wedge u z P) = -wedge u z P := by
  let f (j : Fin q) := subst (exchange (u j) z) P
  have he : subst (exchange (u i) z) (∑ j ∈ Finset.univ.erase i, f j) =
      -(∑ j ∈ Finset.univ.erase i, f j) := by
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij := Ne.symm (Finset.mem_erase.mp hj).1
    unfold f
    rw [exchange_three _ _ _ (hu.ne hij) (hz i), hp.alt _ _ hij, map_neg]
  change subst (exchange (u i) z) (P - ∑ j, f j) = -(P - ∑ j, f j)
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i), map_sub, map_add, he]
  unfold f
  rw [exchange_self]
  abel

lemma wedge_linear (hp : Form d u P) (hl : subst (double z) P = P + P)
    (s : Fin r) (hs : subst (double s) P = P + P) :
    subst (double s) (wedge u z P) = wedge u z P + wedge u z P := by
  have he (i : Fin q) : subst (double s) (subst (exchange (u i) z) P) =
      subst (exchange (u i) z) P + subst (exchange (u i) z) P := by
    rw [double_exchange, ← map_add]
    by_cases h : s = u i
    · rw [h, swap_apply_left, hl]
    by_cases k : s = z
    · rw [k, swap_apply_right, hp.linear]
    rw [swap_apply_of_ne_of_ne h k, hs]
  rw [wedge, map_sub, hs, map_sum]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  abel

theorem Form.wedge (hp : Form d u P) (hu : Function.Injective u)
    (hz : ∀ i, u i ≠ z) (hl : subst (double z) P = P + P) :
    Form d (snoc u z) (Row.wedge u z P) where
  generated := hp.generated.sub (Generated.sum fun _ _ => exchange_gen _ _ hp.generated)
  linear i := by
    cases i using Fin.lastCases with
    | last => rw [snoc_last]; exact wedge_linear hp hl z hl
    | cast i => rw [snoc_cast]; exact wedge_linear hp hl _ (hp.linear i)
  alt i j hij := by
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · contradiction
    · rw [snoc_last, snoc_cast, exchange_comm]; exact wedge_exchange hp hu hz _
    · rw [snoc_cast, snoc_last]; exact wedge_exchange hp hu hz _
    · rename_i i j
      have hne : i ≠ j := fun he => hij (congrArg Fin.castSucc he)
      rw [snoc_cast, snoc_cast]
      let W := Row.wedge u z P
      have he := congrArg (subst (exchange (u j) z))
        (exchange_three _ _ _ (hu.ne hne) (hz i) W)
      rw [exchange_self] at he
      unfold W at he
      rw [wedge_exchange hp hu hz j, map_neg, wedge_exchange hp hu hz i, neg_neg,
        wedge_exchange hp hu hz j] at he
      exact he.symm

end IsoComm.Chart.Row
