import Proof.RowDerivative

/-!
# Collapse to the columns at the origin

The last value of the partial contraction kills every boundary whose
alternating degree is at least the number of surviving columns.
-/

noncomputable section
namespace IsoComm.Chart.Row

open MvPolynomial

variable {n r s q d : ℕ} {u : Fin q → Fin r} {P : PolyR n r}

structure Multi (u : Fin q → Fin r) (P : PolyR n r) : Prop where
  linear : ∀ i, subst (double (u i)) P = P + P
  alt : ∀ i j, i ≠ j → subst (exchange (u i) (u j)) P = -P

theorem Form.multi (hp : Form d u P) : Multi u P := ⟨hp.linear,hp.alt⟩

theorem Multi.support_slots (hp : Multi u P) {m : VarsR n r →₀ ℕ} (hm : P.coeff m ≠ 0) :
    ∃ pos : Fin q → Fin n, Function.Injective pos ∧ ∀ i, m (.inl (u i,pos i)) = 1 := by
  choose pos hpos using fun i => choose_one (row_degree hm (u i) (hp.linear i))
  refine ⟨pos,?_,fun i => by rw [hpos, ite_eq_left rfl]⟩
  intro i k he
  by_contra hik
  have hw : ∀ j, m (.inl (u i,j)) = m (.inl (u k,j)) := fun j => by
    rw [hpos i j, hpos k j, he]
  have h := coeff_rename_mapDomain _ (exchangeVar (n := n) (u i) (u k)).injective P m
  rw [exchange_fixed _ _ m hw, ← exchange_rename, hp.alt i k hik, AddMonoidAlgebra.coeff_neg,
    neg_apply] at h
  exact hm (neg_eq_self.mp h)

/-- An alternating form vanishes when its q slots are supported in fewer
than q columns. -/
lemma Multi.collapse (hp : Multi u P) (g : Rows n r s) (S : Finset (Fin n))
    (hS : S.card < q) (hg : ∀ i j, j ∉ S → g (u i) j = 0) : subst g P = 0 := by
  rw [P.as_sum,map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨pos,hinj,hpos⟩ := hp.support_slots (MvPolynomial.mem_support_iff.mp hm)
  have hex : ∃ i, pos i ∉ S := by
    by_contra! h
    let F : Fin q → ↥S := fun i => ⟨pos i,h i⟩
    have hi : Function.Injective F := fun _ _ he => hinj (congrArg Subtype.val he)
    have := Fintype.card_le_of_injective F hi
    rw [Fintype.card_fin, Fintype.card_coe] at this
    exact hS.not_ge this
  obtain ⟨i,hi⟩ := hex
  rw [subst, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have h : (∏ z, base g z ^ m z) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ (.inl (u i,pos i)))
    rw [hpos,pow_one]
    exact hg _ _ hi
  change _ * (∏ z, base g z ^ m z) = _
  rw [h,mul_zero]

lemma Form.collapse (hp : Form d u P) (g : Rows n r s) (S : Finset (Fin n))
    (hS : S.card < q) (hg : ∀ i j, j ∉ S → g (u i) j = 0) : subst g P = 0 :=
  hp.multi.collapse g S hS hg

namespace Contraction

variable (H : Contraction n) (f : Frame r q)

def annihilates (S : Finset (Fin n)) : Prop := ∀ j, j ∉ S → H.M 1 j = 0

lemma family_boundary_zero (S : Finset (Fin n)) (hS : S.card ≤ q) (h : H.annihilates S)
    {P : PolyR n (r+1)} (hp : Form d (nextSlots f.u) P) :
    (H.family f (subst (relation f.a f.b) P)).eval 1 = 0 := by
  have he := H.family_eval 1 f (subst (relation f.a f.b) P)
  rw [map_one] at he
  rw [he, ← AlgHom.comp_apply, subst_comp]
  apply hp.collapse _ S (Nat.lt_succ_of_le hS)
  intro i j hj
  cases i using Fin.lastCases with
  | last =>
    rw [next_last, relation_last]
    change subst _ (rel f.a f.b j) = 0
    rw [H.T_relation, h j hj, map_zero, zero_mul]
  | cast i => rw [next_cast, relation_cast, subst_v, T_aux, h j hj, map_zero, zero_mul]

end Contraction
end IsoComm.Chart.Row
