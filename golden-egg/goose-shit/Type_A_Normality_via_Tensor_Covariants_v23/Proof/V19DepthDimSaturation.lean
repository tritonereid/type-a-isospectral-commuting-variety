import Proof.Acyclic

/-! # Saturation of a regular quotient under a local depth bound -/

noncomputable section
namespace IsoComm.V19.Hilb.Dimension
open Acyclic RingTheory.Sequence
open scoped Pointwise

variable {A : Type} [CommRing A] [IsNoetherianRing A]
  (I : Ideal A) {M : Type} [AddCommGroup M] [Module A M]

lemma regular_saturation (l : List A) (h : IsWeaklyRegular M l)
    (hb : LocalBound I l.length (ModuleCat.of A M)) :
    Saturated I (Ideal.ofList l • (⊤ : Submodule A M)) := by
  induction l generalizing M with
  | nil =>
    rw [Ideal.ofList_nil,Submodule.bot_smul]
    intro x hx
    exact (localBound_criterion I).detects 0 (ModuleCat.of A M) hb x hx
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := (isWeaklyRegular_cons_iff _ _ _).mp h
    let s := a • (⊤ : Submodule A M)
    have hb' : LocalBound I l.length (ModuleCat.of A M) := by
      intro P _ hP
      exact le_trans (Nat.cast_le.mpr (by simp)) (hb P hP)
    have hq : LocalBound I l.length (ModuleCat.of A (QuotSMulTop a M)) :=
      (localBound_criterion I).step l.length (ModuleCat.of A M) (ModuleCat.of A M) _
        (LinearMap.lsmul A M a) s.mkQ (LinearMap.exact_lsmul_mkQ_smul_top M a)
        ha (Submodule.mkQ_surjective _) hb hb'

    have he : Ideal.ofList (a::l) • (⊤ : Submodule A M) =
        Submodule.comap s.mkQ (Ideal.ofList l • ⊤) := by
      rw [Ideal.ofList_cons_smul,
        Submodule.comap_smul_top_of_surjective _ _ s.mkQ_surjective,
        Submodule.ker_mkQ,sup_comm]
    rw [he]
    intro x hx
    apply ih hl hq (s.mkQ x)
    intro b hb
    obtain ⟨k,hk⟩ := hx b hb
    exact ⟨k,by rw [← map_smul]; exact hk⟩

theorem regular_colon (l : List A) (h : IsWeaklyRegular A l) (x : A)
    (hb : ∀ (P : Ideal A) [P.IsPrime], (Ideal.ofList l).colon {x} ≤ P →
      ∃ t : List (Localization.AtPrime P), t.length = l.length+1 ∧
        (∀ y ∈ t, y ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P)) ∧
        IsWeaklyRegular (Localization.AtPrime P) t) : x ∈ Ideal.ofList l := by
  let J := (Ideal.ofList l).colon {x}
  have hl : LocalBound J l.length (ModuleCat.of A A) := by
    intro P _ hp
    obtain ⟨t,ht,hm,hr⟩ := hb P hp
    let e : LocalizedModule.AtPrime P A ≃ₗ[Localization.AtPrime P] Localization.AtPrime P :=
      LinearEquiv.extendScalarsOfIsLocalization P.primeCompl (Localization.AtPrime P)
        (IsLocalizedModule.iso P.primeCompl (Algebra.linearMap A (Localization.AtPrime P)))

    have hd := depth_of_regular _ (ModuleCat.of _ (Localization.AtPrime P)) t hm hr
    rw [ht] at hd
    rw [IsLocalRing.depth_eq_of_linearEquiv e]
    exact hd
  have hs := regular_saturation J l h hl
  rw [Ideal.smul_eq_mul,Ideal.mul_top] at hs
  exact hs x fun a ha => ⟨1,by rw [pow_one];exact Submodule.mem_colon_singleton.mp ha⟩

end IsoComm.V19.Hilb.Dimension
