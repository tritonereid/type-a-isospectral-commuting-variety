import Proof.Acyclic
import Mathlib.RingTheory.Regular.LinearMap

/-!
# From local depth bounds to the grade of an ideal

Vanishing of elements supported on V(I) gives a regular element in I.
Successively pass to its quotient, using the local depth lemma.
-/
noncomputable section
namespace IsoComm.V23.Pair
open Acyclic RingTheory.Sequence
open scoped Pointwise
set_option maxHeartbeats 550000

variable {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)

lemma regular_element (n : ℕ) (M : ModuleCat.{0} R) [Module.Finite R M]
    (h : LocalBound I n M) : ∃ a ∈ I, IsSMulRegular M a := by
    have hh : Subsingleton ((R ⧸ I) →ₗ[R] M) := by
      apply subsingleton_of_forall_eq 0
      intro f
      apply LinearMap.ext
      intro x
      apply (localBound_criterion I).detects _ _ h
      intro a ha
      refine ⟨1,?_⟩
      have hm : a ∈ Module.annihilator R (R ⧸ I) := by rw [Ideal.annihilator_quotient]; exact ha
      rw [pow_one,← map_smul, Module.mem_annihilator.mp hm x,map_zero]
    obtain ⟨a,ha,hr⟩ := IsSMulRegular.subsingleton_linearMap_iff.mp hh
    rw [Ideal.annihilator_quotient] at ha
    exact ⟨a,ha,hr⟩

lemma regular_at_depth (n : ℕ) (M : ModuleCat.{0} R) [Module.Finite R M]
    (h : LocalBound I n M) :
    ∃ rs : List R, rs.length = n+1 ∧ (∀ r ∈ rs, r ∈ I) ∧ IsWeaklyRegular M rs := by
  induction n generalizing M with
  | zero =>
      obtain ⟨a,ha,hr⟩ := regular_element I _ _ h
      exact ⟨[a],rfl,by simpa using ha, (isWeaklyRegular_cons_iff _ _ _).mpr ⟨hr,by simp⟩⟩
  | succ n ih =>
      obtain ⟨a,ha,hr⟩ := regular_element I _ _ h
      let s := a • (⊤ : Submodule R M)
      have h' : LocalBound I n M := by
        intro P _ hP
        exact le_trans (Nat.cast_le.mpr (by omega)) (h P hP)
      have hq : LocalBound I n (ModuleCat.of R (QuotSMulTop a M)) :=
        (localBound_criterion I).step n M M _ (LinearMap.lsmul R M a) s.mkQ
          (LinearMap.exact_lsmul_mkQ_smul_top M a) hr (Submodule.mkQ_surjective _) h h'
      obtain ⟨l,hl,hm,hr'⟩ := ih _ hq
      exact ⟨a::l,by simp [hl],by simpa [ha] using hm,
        (isWeaklyRegular_cons_iff _ _ _).mpr ⟨hr,hr'⟩⟩

theorem grade (d : ℕ) (h : ∀ (p : Ideal R) [p.IsPrime], I ≤ p →
    ∃ l : List (Localization.AtPrime p), l.length = d ∧
      (∀ x ∈ l, x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p)) ∧
        IsWeaklyRegular (Localization.AtPrime p) l) :
    (d : ℕ∞) ≤ I.depth (ModuleCat.of R R) := by
  cases d with
  | zero => simp
  | succ n =>
    have hb : LocalBound I n (ModuleCat.of R R) := by
      intro P _ hp
      obtain ⟨l,hl,hm,hr⟩ := h P hp
      let e : LocalizedModule.AtPrime P R ≃ₗ[Localization.AtPrime P] Localization.AtPrime P :=
        LinearEquiv.extendScalarsOfIsLocalization P.primeCompl (Localization.AtPrime P)
          (IsLocalizedModule.iso P.primeCompl (Algebra.linearMap R (Localization.AtPrime P)))
      have hd := depth_of_regular _ (ModuleCat.of _ (Localization.AtPrime P)) l hm hr
      rw [hl] at hd
      rw [IsLocalRing.depth_eq_of_linearEquiv e]
      exact hd
    obtain ⟨rs,h₁,h₂,h₃⟩ := regular_at_depth I _ _ hb
    rw [← h₁]
    exact depth_of_regular I _ rs h₂ h₃

end IsoComm.V23.Pair
