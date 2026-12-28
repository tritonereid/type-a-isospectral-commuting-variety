import Proof.V19CxActions
import Proof.V19DepthStratum
import Mathlib.Algebra.Module.LocalizedModule.AtPrime

/-!
# Support of a face at arbitrary scheme points

At a prime the entries, taken over all consistent diagonal labellings,
are jointly faithful after localization. The proof clears the other
labellings by a product of coordinate differences outside the prime.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

open scoped Classical

variable (P : Ideal (TestPoly n m))

def residue (u : Label n m) : (TestPoly n m ⧸ P) × (TestPoly n m ⧸ P) :=
  (Ideal.Quotient.mk P (X (varX u)), Ideal.Quotient.mk P (X (varY u)))

@[simp] lemma residue_inl (i : Fin n) : residue P (.inl i) = (PrimeStratum P).z i := rfl
@[simp] lemma residue_inr (k : Fin m) : residue P (.inr k) = (PrimeStratum P).p k := rfl

def Matches (c : Labels n m) : Prop :=
  ∀ k, residue P (c k) = (PrimeStratum P).p k

lemma Matches.subset_hits {P : Ideal (TestPoly n m)} {c : Labels n m}
    (h : Matches P c) (hc : Valid D c) : D ⊆ (PrimeStratum P).hits := by
  intro k hk
  obtain ⟨i, hi⟩ := hc.active k hk
  exact ((PrimeStratum P).mem_hits _).mpr ⟨i, by simpa [hi] using h k⟩

lemma bad_difference (c : Labels n m) (hc : Valid D c) (h : ¬Matches P c) :
    ∃ f : TestPoly n m, f ∉ P ∧ ev c f = 0 := by
  obtain ⟨k,hk⟩ := not_forall.mp h
  have hkd : k ∈ D := by
    by_contra hk'
    exact hk (by rw [hc.free k hk', residue_inr])
  obtain ⟨i,hi⟩ := hc.active k hkd
  by_cases hx : (residue P (c k)).1 = ((PrimeStratum P).p k).1
  · have hy : (residue P (c k)).2 ≠ ((PrimeStratum P).p k).2 :=
      fun e => hk (Prod.ext hx e)
    refine ⟨X (varY (c k)) - X (.inr (.inr k)), ?_, ?_⟩
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact hy
    · rw [map_sub,ev_X,ev_X]
      simp [repl,hi,varY]
  · refine ⟨X (varX (c k)) - X (.inr (.inl k)), ?_, ?_⟩
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact hx
    · rw [map_sub,ev_X,ev_X]
      simp [repl,hi,varX]

variable [P.IsPrime]

theorem local_rel (D : Finset (Fin m)) (F : Raw n m)
    (h : ∀ c, Valid D c → Matches P c → ∀ t, entry c t F = 0) :
    ∃ r ∈ P.primeCompl, r • pack n D F = 0 := by
  have H (c : Labels n m) :
      ∃ f ∈ P.primeCompl, Valid D c → ¬ Matches P c → ev c f = 0 := by
    by_cases hv : Valid D c ∧ ¬ Matches P c
    · obtain ⟨f,hf,he⟩ := bad_difference P c hv.1 hv.2
      exact ⟨f,hf,fun _ _ => he⟩
    · exact ⟨1,P.primeCompl.one_mem,fun h₁ h₂ => (hv ⟨h₁,h₂⟩).elim⟩
  choose f hf he using H
  refine ⟨∏ c, f c, P.primeCompl.prod_mem (fun i _ => hf i), ?_⟩
  rw [← map_smul,pack_eq_zero]
  intro c hc t
  rw [entry_smul]
  by_cases hm : Matches P c
  · rw [h c hc hm, mul_zero]
  · rw [map_prod,Finset.prod_eq_zero (Finset.mem_univ c) (he c hc hm),zero_mul]

theorem subsingleton_of_not_subset (D : Finset (Fin m))
    (h : ¬ D ⊆ (PrimeStratum P).hits) :
    Subsingleton (LocalizedModule.AtPrime P (Face n D)) := by
  refine LocalizedModule.subsingleton_iff.mpr (fun x => ?_)
  obtain ⟨F,rfl⟩ := pack_surjective _ _ x
  exact local_rel P D F fun _ hc hm => (h (hm.subset_hits hc)).elim

theorem subset_hits (D : Finset (Fin m)) [Nontrivial (LocalizedModule.AtPrime P (Face n D))] :
    D ⊆ (PrimeStratum P).hits := by
  by_contra h
  exact not_subsingleton _ (subsingleton_of_not_subset P D h)

theorem face_degree_bound (D : Finset (Fin m))
    [Nontrivial (LocalizedModule.AtPrime P (Face n D))] :
    D.card ≤ (PrimeStratum P).rank :=
  (Finset.card_le_card (subset_hits P D)).trans (PrimeStratum P).hits_le

theorem face_degree_eq (D : Finset (Fin m)) (hd : D.card = (PrimeStratum P).rank)
    [Nontrivial (LocalizedModule.AtPrime P (Face n D))] :
    D = (PrimeStratum P).hits :=
  Finset.eq_of_subset_of_card_le (subset_hits P D) (hd ▸ (PrimeStratum P).hits_le)

end IsoComm.V19.Cx
