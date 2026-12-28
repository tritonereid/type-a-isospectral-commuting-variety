import Proof.MatchingLift

/-!
# Every graph polynomial gives a sum of insertions
-/

noncomputable section
namespace IsoComm.Coloring
open Equiv Cov Diag MvPolynomial Chart.Row
variable {n m : ℕ}

lemma coeff_base (P : Coeff n) :
    Base (fun p : Param n => eval (Sum.elim p.2.1 p.2.2) P) := by
  induction P using MvPolynomial.induction_on with
  | C => simp only [eval_C]; exact Base.const _
  | add _ _ ha hb => simp only [map_add]; exact ha.add hb
  | mul_X _ z ha =>
    simp only [map_mul,eval_X]
    apply ha.mul
    cases z with
    | inl i => exact Base.first i
    | inr i => exact Base.second i

lemma graph_monomial (u : ((Fin n ⊕ Fin n) ⊕ (Fin m ⊕ Fin m)) →₀ ℕ) (z : ℂ) :
    ∃ (a b : Fin m → ℕ) (P : Coeff n), ∀ (p : Param n) (s : Word n m),
      eval (Sum.elim p.2.1 p.2.2) (pull s (monomial u z)) =
        edgeValue p s a b * eval (Sum.elim p.2.1 p.2.2) P := by
  let g : (Fin n ⊕ Fin n) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => u (.inl i))
  refine ⟨fun i => u (.inr (.inl i)),fun i => u (.inr (.inr i)),monomial g z,?_⟩
  intro p s
  rw [pull,eval_rename,MvPolynomial.eval_monomial,MvPolynomial.eval_monomial,
    Finsupp.prod_fintype u _ (fun _ => pow_zero _),
    Finsupp.prod_fintype g _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, Fintype.prod_sum_type (α₁ := Fin m) (α₂ := Fin m)]
  simp only [g, Finsupp.equivFunOnFinite_symm_apply_apply,Function.comp_apply,Sum.elim_inl,
    Sum.elim_inr,id_eq,Sum.map_inl,Sum.map_inr,edgeValue,Finset.prod_mul_distrib]
  ring

lemma view_add_entry (p : Param n) (T U : TensorCov n m) (r s : Word n m) :
    view p (T+U) r s = view p T r s + view p U r s :=
  map_add (atPoint p) _ _

lemma view_sub_entry (p : Param n) (T U : TensorCov n m) (r s : Word n m) :
    view p (T-U) r s = view p T r s - view p U r s :=
  map_sub (atPoint p) _ _

theorem graph_lift (β : Perm (Fin m)) (H : TestPoly n m) :
    ∃ T ∈ pieces n m, ∀ (p : Param n) r s, view p T r s =
      if targets β s = r then eval (Sum.elim p.2.1 p.2.2) (pull s H) else 0 := by
  induction H using MvPolynomial.induction_on' with
  | monomial u z =>
    obtain ⟨a,b,P,h⟩ := graph_monomial u z
    obtain ⟨T,hT,he⟩ := matching_lift β a b (coeff_base P)
    exact ⟨T,hT,fun p r s => by rw [h,he]⟩
  | add _ _ hx hy =>
    obtain ⟨T,hT,ht⟩ := hx
    obtain ⟨U,hU,hu⟩ := hy
    refine ⟨T+U,Submodule.add_mem _ hT hU,fun p r s => ?_⟩
    rw [view_add_entry,ht,hu,map_add,map_add]
    split_ifs <;> simp

end IsoComm.Coloring
