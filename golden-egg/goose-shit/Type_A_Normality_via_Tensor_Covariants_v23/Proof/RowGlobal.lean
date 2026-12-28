import Proof.RowMerge

/-!
# Global lifting from the zero- and one-origin strata

An obstruction to a global lift has an associated prime. On strata with
at least two origin labels the depth of the image module is at least two,
so the obstruction cannot have an associated prime there.
-/

noncomputable section
namespace IsoComm

namespace Acyclic
universe u
variable {R : Type u} [CommRing R] {M N T : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup T] [Module R T]

lemma local_cokernel_depth (p : Ideal R) [p.IsPrime] (f : M →ₗ[R] N) (g : N →ₗ[R] T)
    (hfg : Function.Exact f g) (hN : 2 ≤ localDepth p (N ⧸ LinearMap.range f))
    (hT : 1 ≤ localDepth p T) : 1 ≤ localDepth p (T ⧸ LinearMap.range g) := by
  let j := (LinearMap.range f).liftQ g hfg.linearMap_ker_eq.ge
  have hj : Function.Injective j := LinearMap.ker_eq_bot.mp
    (Submodule.ker_liftQ_eq_bot _ g _ hfg.linearMap_ker_eq.le)
  have he : Function.Exact j (LinearMap.range g).mkQ := by
    intro x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨(LinearMap.range f).mkQ y, rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨y,rfl⟩ := (LinearMap.range f).mkQ_surjective y
      exact ⟨y,rfl⟩
  exact depth_step _ 0 _ _
    (LocalizedModule.map_exact p.primeCompl j _ he)
    (LocalizedModule.map_injective p.primeCompl j hj)
    (LocalizedModule.map_surjective p.primeCompl _ (Submodule.mkQ_surjective _))
    (by simpa using! hN) (by simpa using! hT)

/-- It suffices to solve a linear lifting problem at primes at which an
associated obstruction is possible. -/
theorem global_lift [IsNoetherianRing R] (f : M →ₗ[R] N) (g : N →ₗ[R] T)
    (hfg : Function.Exact f g) (x : T)
    (hloc : ∀ (p : Ideal R) [p.IsPrime],
      (∃ c : R, c ∉ p ∧ c • x ∈ LinearMap.range g) ∨
        (2 ≤ localDepth p (N ⧸ LinearMap.range f) ∧ 1 ≤ localDepth p T)) :
    x ∈ LinearMap.range g := by
  let Z := LinearMap.range g
  rw [← Submodule.Quotient.mk_eq_zero]
  by_contra hn
  obtain ⟨p,hp,hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R (Z.mkQ x) hn
  have := hp.isPrime
  rcases hloc p with ⟨c,hc,hcx⟩|⟨hN,hT⟩
  · apply hc
    apply hle
    rw [Submodule.mem_colon_singleton, ← map_smul, Submodule.mkQ_apply,
      Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact hcx
  · have hloc' := Module.associatedPrimes.mem_associatedPrimes_atPrime_of_mem_associatedPrimes hp
    have h0 := depth_zero_of_associated (AssociatedPrimes.mem_iff.mp hloc') le_rfl
    have h := local_cokernel_depth p f g hfg hN hT
    rw [localDepth,IsLocalRing.depth,h0] at h
    exact (by simp : ¬ (1 : ℕ∞) ≤ 0) h

end Acyclic

namespace Chart.Row

open MvPolynomial Acyclic RingTheory.Sequence

variable {n r : ℕ} {P : PolyR n r}

lemma poly_depth (p : Ideal (Coeff n)) [p.IsPrime] (hp : 0 < countOrigins p) :
    1 ≤ localDepth p (PolyR n r) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  have hr : IsWeaklyRegular (PolyR n r) [first i] := by
    rw [isWeaklyRegular_singleton_iff,isSMulRegular_iff_right_eq_zero_of_smul]
    intro P h
    rw [smul_eq,include_first] at h
    exact (mul_eq_zero.mp h).resolve_left (X_ne_zero _)
  simpa using localDepth_of_regular p [first i]
    (by simpa using (mem_origins.mp hi).1) hr

theorem global_merge (hI : ∀ k, Interpolation n k 1) (t : Fin r)
    (hloc : ∀ (p : Ideal (Coeff n)) [p.IsPrime], countOrigins p ≤ 1 →
      ∃ c : Coeff n, c ∉ p ∧ c • P ∈ LinearMap.range (mergeMap n 1 t)) :
    P ∈ LinearMap.range (mergeMap n 1 t) := by
  apply global_lift _ _ (merge_exact hI t)
  intro p hp
  rcases le_or_gt (countOrigins p) 1 with h|h
  · exact Or.inl (hloc p h)
  · exact Or.inr ⟨depth_two_origins hI (Fin.castSucc_ne_last t) p h,poly_depth p (by omega)⟩

end Chart.Row
end IsoComm
