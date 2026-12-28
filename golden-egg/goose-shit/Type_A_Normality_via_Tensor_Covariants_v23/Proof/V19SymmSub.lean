import Proof.V19CxSupport

/-!
# Substitutions on a diagonal stratum

At a prime with distinct z-coordinates each surviving face has a unique
labelling. Its coefficient ring is computed using commuting idempotent
substitutions. This allows us to prove the covariant part of Lemma 4.2 by
an explicit contraction, without appealing to a geometric vanishing theorem.
-/

noncomputable section
namespace IsoComm.V19.Cx.Symm
open Coloring MvPolynomial Equiv
open scoped Classical

variable {n m : ℕ} {D E H : Finset (Fin m)} {P : Ideal (TestPoly n m)}
  {c : Labels n m}

theorem eval_residue (hc : Matches P c) (f : TestPoly n m) :
    Ideal.Quotient.mk P (ev c f) = Ideal.Quotient.mk P f := by
  let q := Ideal.Quotient.mkₐ ℂ P
  suffices q.comp (ev c) = q from DFunLike.congr_fun this f
  apply algHom_ext
  rintro (i|k|k)
  · rw [AlgHom.comp_apply,ev_X]
    rfl
  · rw [AlgHom.comp_apply,ev_X]
    exact congrArg Prod.fst (hc k)
  · rw [AlgHom.comp_apply,ev_X]
    exact congrArg Prod.snd (hc k)

theorem outside (hc : Matches P c) {f : TestPoly n m} (hf : f ∉ P) : ev c f ≠ 0 := by
  intro h
  apply hf
  rw [← Ideal.Quotient.eq_zero_iff_mem,← eval_residue hc,h,map_zero]

lemma exists_match (P : Ideal (TestPoly n m)) :
    ∃ c, Valid (PrimeStratum P).hits c ∧ Matches P c := by
  have h : ∀ k ∈ (PrimeStratum P).hits, ∃ i, (PrimeStratum P).z i = (PrimeStratum P).p k :=
    fun k hk => ((PrimeStratum P).mem_hits k).mp hk
  choose i hi using h
  let b (k : Fin m) : Label n m :=
    if hk : k ∈ (PrimeStratum P).hits then .inl (i k hk) else .inr k
  refine ⟨b,⟨fun k hk => ⟨i k hk,dite_eq_left hk⟩,fun k hk => dite_eq_right hk⟩,?_⟩
  intro k
  by_cases hk : k ∈ (PrimeStratum P).hits
  · simp only [b,dite_eq_left hk,residue_inl,hi k hk]
  · simp only [b,dite_eq_right hk,residue_inr]

lemma match_trunc (hm : Matches P c) (D : Finset (Fin m)) :
    Matches P (truncate D c) := by
  intro k
  by_cases hk : k ∈ D <;> simp [truncate,hk,hm k]

lemma unique_match (hz : Function.Injective (PrimeStratum P).z) (hc : Valid H c)
    (hm : Matches P c) {b : Labels n m} (hb : Valid D b) (hn : Matches P b)
    (hd : D ⊆ H) : b = truncate D c := by
  funext k
  by_cases hk : k ∈ D
  · obtain ⟨i,hi⟩ := hc.active k (hd hk)
    obtain ⟨j,hj⟩ := hb.active k hk
    have he : j = i := hz (by
      change residue P (.inl j) = residue P (.inl i)
      rw [← hi, ← hj, hm k, hn k])
    simp [truncate,hk,hj,hi,he]
  · simp [hb.free k hk,truncate,hk]

/-- Restrict to the simultaneous graph of the coordinates in D. -/
def sub (c : Labels n m) (D : Finset (Fin m)) := ev (truncate D c)

theorem sub_sub (hc : Valid H c) (_h : D ⊆ H) (g : E ⊆ H) (f : TestPoly n m) :
    sub c D (sub c E f) = sub c (D ∪ E) f := by
  rw [sub,sub,sub,ev_ev]
  congr 2
  funext k
  by_cases hk : k ∈ E
  · obtain ⟨i,hi⟩ := hc.active k (g hk)
    simp [truncate,hk,hi]
  · simp [truncate,hk]

theorem sub_of_subset (hc : Valid H c) (h : D ⊆ H) (g : E ⊆ D) (f : TestPoly n m) :
    sub c D (sub c E f) = sub c D f := by
  rw [sub_sub hc h (g.trans h), Finset.union_eq_left.mpr g]

theorem sub_idem (hc : Valid H c) (h : D ⊆ H) (f : TestPoly n m) :
    sub c D (sub c D f) = sub c D f :=
  sub_of_subset hc h (Finset.Subset.refl D) f

end IsoComm.V19.Cx.Symm
