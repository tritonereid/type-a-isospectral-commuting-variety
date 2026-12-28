import Proof.V24DepthInputCohen
import Mathlib.RingTheory.Regular.LinearMap

/-!
# Depth along a closed set

For finite modules over Noetherian rings, pointwise local depth bounds
at all primes over an ideal produce a common weakly regular sequence in
the ideal. We deduce the height estimate for Cohen–Macaulay rings and
then the loss of at most the length of a projective resolution.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
open Acyclic RingTheory.Sequence
open scoped Pointwise

variable [IsNoetherianRing R] (I : Ideal R) (M : ModuleCat.{0} R) [Module.Finite R M]

lemma regular_element (h : LocalBound I d M) : ∃ x ∈ I, IsSMulRegular M x := by
  have h0 : Subsingleton ((R ⧸ I) →ₗ[R] M) := by
    apply subsingleton_of_forall_eq 0
    intro f
    apply LinearMap.ext
    intro x
    apply (localBound_criterion I).detects d M h (f x)
    intro a ha
    refine ⟨1,?_⟩
    rw [pow_one, ← map_smul, Module.mem_annihilator.mp
      (show a ∈ Module.annihilator R (R ⧸ I) by rwa [Ideal.annihilator_quotient]) x, map_zero]
  simpa only [Ideal.annihilator_quotient] using
    (IsSMulRegular.subsingleton_linearMap_iff.mp h0)

theorem regular_sequence (h : ∀ (P : Ideal R) [P.IsPrime], I ≤ P →
    (d : ℕ∞) ≤ IsLocalRing.depth
      (ModuleCat.of (Localization.AtPrime P) (LocalizedModule.AtPrime P M))) :
    ∃ l : List R, l.length = d ∧ (∀ x ∈ l, x ∈ I) ∧ IsWeaklyRegular M l := by
  induction d generalizing M with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ d ih =>
    obtain ⟨x,hx,hr⟩ := regular_element (d:=d) I M h
    let N := ModuleCat.of R (QuotSMulTop x M)
    have hN : ∀ (P : Ideal R) [P.IsPrime], I ≤ P →
        (d : ℕ∞) ≤ IsLocalRing.depth
          (ModuleCat.of (Localization.AtPrime P) (LocalizedModule.AtPrime P N)) := by
      cases d with
      | zero => intro P _ _; simp
      | succ d =>
        apply (localBound_criterion I).step d M M N
          (LinearMap.lsmul R M x) (x • (⊤ : Submodule R M)).mkQ
          (LinearMap.exact_lsmul_mkQ_smul_top M x) hr (Submodule.mkQ_surjective _) h
        intro P _ hp
        exact le_trans (Nat.cast_le.mpr (Nat.le_succ (d+1))) (h P hp)
    obtain ⟨l,hl,hm,hs⟩ := ih N hN
    exact ⟨x::l,by simp [hl], by simp only [List.forall_mem_cons]; exact ⟨hx, hm⟩, (isWeaklyRegular_cons_iff _ _ _).mpr ⟨hr,hs⟩⟩

theorem depth_from_points (h : ∀ (P : Ideal R) [P.IsPrime], I ≤ P →
    (d : ℕ∞) ≤ IsLocalRing.depth
      (ModuleCat.of (Localization.AtPrime P) (LocalizedModule.AtPrime P M))) :
    (d : ℕ∞) ≤ I.depth M := by
  obtain ⟨l,hl,hm,hr⟩ := regular_sequence I M h
  rw [← hl]
  exact Acyclic.depth_of_regular I M l hm hr

theorem CohenMacaulay.of_localization [Algebra R S] (D : Submonoid R) [IsLocalization D S]
    [IsNoetherianRing S] (h : CohenMacaulay R) : CohenMacaulay S := by
  intro Q _
  refine le_antisymm (depthAt_le Q) ?_
  rw [← IsLocalization.height_under D Q, ← h (Q.under R)]
  have := IsLocalization.flat S D
  exact local_depth_flat (Q.under R) Q

theorem CohenMacaulay.depth (h : CohenMacaulay R) (hd : (d : ℕ∞) ≤ I.height) :
    (d : ℕ∞) ≤ I.depth (ModuleCat.of R R) := by
  apply depth_from_points
  intro P _ hp
  let e : LocalizedModule.AtPrime P R ≃ₗ[Localization.AtPrime P] Localization.AtPrime P :=
    LinearEquiv.extendScalarsOfIsLocalization P.primeCompl (Localization.AtPrime P)
      (IsLocalizedModule.iso P.primeCompl (Algebra.linearMap R (Localization.AtPrime P)))
  rw [IsLocalRing.depth_eq_of_linearEquiv e, h P]
  exact hd.trans (Ideal.height_mono hp)

omit [Module.Finite R M] in
theorem CohenMacaulay.ideal_bound [IsLocalRing R] (h : CohenMacaulay R) (hi : I ≠ ⊤)
    {k : ℕ} (hd : (d : ℕ∞) ≤ I.height) (hp : HasProjectiveDimensionLE M k) :
    (d : ℕ∞) ≤ I.depth M + k :=
  (h.depth I hd).trans (depth_from_projective I hi M hp)

end IsoComm.V23.DepthInput
