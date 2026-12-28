import Proof.V19CxCube

/-!
# The one-factor tensor evaluation

When factor k enters degree one, the symbol eⱼ disappears and vⱼ
becomes a new linear input. For fixed target diagonal labels c,t, its
contribution is zero unless tⱼ = cₖ. Otherwise it is exactly the
corresponding old coefficient, with the free variable pₖ specialized
to the eigenvalue cₖ. The sum ranges over all input positions j.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

variable {k : Fin m} {c : Labels n m}

lemma Valid.truncate_insert (hc : Valid (insert k D) c) (hk : k ∉ D) :
    Cx.truncate D c = Function.update c k (.inr k) := by
  funext l
  by_cases e : l = k
  · subst l
    simp [Cx.truncate,hk]
  · rw [Function.update_of_ne e,Cx.truncate]
    split
    · rfl
    · rename_i h
      exact (hc.free l (by simp [e,h])).symm

lemma Valid.free_iff (hc : Valid D c) {j k : Fin m} (hk : k ∉ D) :
    c j = .inr k ↔ j = k := by
  constructor
  · intro e
    by_cases hj : j ∈ D
    · obtain ⟨i,hi⟩ := hc.active _ hj
      exact (Sum.inl_ne_inr (hi.symm.trans e)).elim
    rw [hc.free j hj] at e
    exact Sum.inr.inj e
  · rintro rfl
    exact hc.free _ hk

lemma update_iff (hc : Valid (insert k D) c) (hk : k ∉ D)
    (t : Labels n m) (σ : Orderings m) (j : Fin m) :
    t j = c k ∧ Function.update t j (.inr k) = truncate D c ∘ σ ↔
      j = σ.symm k ∧ t = c ∘ σ := by
  constructor
  · rintro ⟨ht,he⟩
    have hj : σ j = k := ((hc.truncate (Finset.subset_insert k D)).free_iff hk).mp (by
      change (truncate D c ∘ σ) j = _
      rw [← he, Function.update_self])
    refine ⟨(σ.eq_symm_apply).mpr hj,?_⟩
    funext i
    by_cases hi : i = j
    · subst i; rw [Function.comp_apply,hj,ht]
    · have e := congrFun he i
      rw [Function.update_of_ne hi,Function.comp_apply,hc.truncate_insert hk,
        Function.update_of_ne (by exact fun h => hi (σ.injective (h.trans hj.symm)))] at e
      exact e
  · rintro ⟨rfl,rfl⟩
    refine ⟨by simp,?_⟩
    rw [hc.truncate_insert hk]
    funext i
    by_cases hi : i = σ.symm k
    · subst i; simp
    · rw [Function.update_of_ne hi,Function.comp_apply,Function.comp_apply,
        Function.update_of_ne (fun h => hi ((σ.eq_symm_apply).mpr h))]

lemma edge_sum_term (hc : Valid (insert k D) c) (hk : k ∉ D) (t : Labels n m)
    (σ : Orderings m) (f : TestPoly n m) :
    (∑ j, if t j = c k ∧ Function.update t j (.inr k) = truncate D c ∘ σ
          then ev c f else 0) = if t = c ∘ σ then ev c f else 0 := by
  simp only [update_iff hc hk t σ,ite_and,Fintype.sum_ite_eq']

theorem entry_edge (hc : Valid (insert k D) c) (hk : k ∉ D)
    (t : Labels n m) (F : Raw n m) :
    entry c t F = ∑ j, if t j = c k then
      ev c (entry (truncate D c) (Function.update t j (.inr k)) F) else 0 := by
  have step (j : Fin m) :
      (if t j = c k then ev c (entry (truncate D c) (Function.update t j (.inr k)) F) else 0) =
      ∑ σ : Orderings m, if t j = c k ∧ Function.update t j (.inr k) = truncate D c ∘ σ
        then ev c (F σ) else 0 := by
    by_cases hj : t j = c k
    · simp [hj,entry,map_sum,apply_ite (ev c),ev_ev,
        hc.merge_truncate (Finset.subset_insert k D)]
    · simp [hj]
  conv_rhs =>
    simp only [step]
    rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun σ _ => (edge_sum_term hc hk t σ _).symm)

end IsoComm.V19.Cx
