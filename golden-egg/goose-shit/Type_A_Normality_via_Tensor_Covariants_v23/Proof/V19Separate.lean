import Proof.V19Operators

/-!
# Polynomial separation of the input orderings

Construct a separability element with a nonzero invariant denominator.
No choice of roots, generic-point argument or extension of the ground
field is needed. This is also used to verify the formula in Proposition 5.1.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Cx Coloring Equiv
open scoped Classical

variable {n m : ℕ}

lemma moving (n : ℕ) {σ : Orderings m} (h : σ ≠ 1) :
    ∃ a : R n m, qPoly σ a ≠ a := by
  by_contra! he
  apply h
  ext k : 1
  apply px_inj n m
  rw [← q_px,he]
  rfl

private theorem separate (n : ℕ) (T : Finset (Orderings m)) (h : 1 ∉ T) :
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → R n m),
      (∑ j, a j * b j) ≠ 0 ∧ ∀ σ ∈ T, ∑ j, a j * qPoly σ (b j) = 0 := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨Unit,inferInstance,fun _ => 1,fun _ => 1,by simp⟩
  | @insert τ T _ ih =>
    obtain ⟨hτ,hT⟩ := not_or.mp (mt Finset.mem_insert.mpr h)
    obtain ⟨p,hp⟩ := moving n (Ne.symm hτ)
    obtain ⟨ι,hι,a,b,h₀,h₁⟩ := ih hT
    let u : ι ⊕ ι → R n m := Sum.elim a (fun i => - (a i * qPoly τ p))
    let v : ι ⊕ ι → R n m := Sum.elim (fun i => b i * p) b
    have H (σ : Orderings m) :
        ∑ j, u j * qPoly σ (v j) = (∑ j, a j * qPoly σ (b j)) * (qPoly σ p - qPoly τ p) := by
      simp only [u,v,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,map_mul,
        neg_mul,Finset.sum_neg_distrib]
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib,Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [mul_sub,← mul_assoc, mul_right_comm (a j) (qPoly τ p)]
    refine ⟨ι ⊕ ι,inferInstance,u,v,?_,?_⟩
    · have he := H 1
      simp only [q_id] at he
      rw [he]
      exact mul_ne_zero h₀ (sub_ne_zero.mpr hp.symm)
    · intro σ hσ
      rw [H]
      rcases Finset.mem_insert.mp hσ with rfl|h'
      · rw [sub_self,mul_zero]
      · rw [h₁ _ h',zero_mul]

structure Splitter (n m : ℕ) where
  ι : Type
  [ft : Fintype ι]
  a : ι → R n m
  b : ι → R n m
  D : R n m
  ne : D ≠ 0
  inv : fixed (embed n m D)
  formula : ∀ σ : Orderings m, ∑ j, a j * qPoly σ (b j) = if σ = 1 then D else 0

attribute [instance] Splitter.ft

theorem splitter_exists (n m : ℕ) : Nonempty (Splitter n m) := by
  obtain ⟨ι,hι,a,b,h₀,h₁⟩ := separate n ((Finset.univ : Finset (Orderings m)).erase 1)
    (Finset.notMem_erase _ _)
  let d := ∑ j, a j * b j
  let u := ∏ σ ∈ (Finset.univ : Finset (Orderings m)).erase 1, qPoly σ d
  let D := ∏ σ : Orderings m, qPoly σ d
  have he : D = u * d := by
    simpa only [q_id] using
      (Finset.prod_erase_mul (Finset.univ : Finset (Orderings m)) (fun σ => qPoly σ d)
        (Finset.mem_univ 1)).symm
  have hn : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun σ _ => by
    change permR n σ d ≠ 0
    exact (map_ne_zero_iff _ (permR n σ).injective).mpr h₀)
  have hi : fixed (embed n m D) := by
    have hh := fixed_orbit_prod (embed n m d)
    simpa only [D,map_prod,perm_embed] using hh
  refine ⟨⟨ι,fun j => u * a j,b,D,hn,hi,?_⟩⟩
  intro σ
  simp only [mul_assoc,← Finset.mul_sum]
  by_cases hσ : σ = 1
  · simp only [hσ,q_id,ite_true,he]
    rfl
  rw [ite_eq_right hσ,h₁ σ (by simp [hσ]),mul_zero]

end IsoComm.V19.Hilb
