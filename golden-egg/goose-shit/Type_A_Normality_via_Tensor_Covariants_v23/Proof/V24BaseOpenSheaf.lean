import Proof.V24SingleMarkStalk

/-!
# Restricting the associated sheaf to an open in an affine scheme

A common denominator clearing a kernel and a cokernel makes the
corresponding sheaf map invertible. The denominator can vary with
the prime. This applies to the zero endomorphism as well.
-/

noncomputable section
namespace IsoComm.V23.BaseOpen
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000
open AlgebraicGeometry Scheme.Modules IsoComm.V23.Affine

variable {A : CommRingCat.{0}} {M N : ModuleCat.{0} A}

abbrev on (V : (Spec A).Opens) := tilde.functor A ⋙ restrictFunctor V.ι

def Clears (f : M ⟶ N) (b : A) : Prop :=
  (∀ a : M, f a = 0 → b • a = 0) ∧ ∀ y : N, ∃ a : M, f a = b • y

variable (f : M ⟶ N) (x : PrimeSpectrum A)

theorem localize {b : A} (hb : b ∈ x.asIdeal.primeCompl) (h : Clears f b) :
    Function.Bijective (LocalizedModule.map x.asIdeal.primeCompl f.hom) := by
  let v : x.asIdeal.primeCompl := ⟨b,hb⟩
  constructor
  · intro a a' he
    induction a using LocalizedModule.induction_on with
    | _ a s =>
      induction a' using LocalizedModule.induction_on with
      | _ a' t =>
        rw [LocalizedModule.map_mk,LocalizedModule.map_mk,LocalizedModule.mk_eq] at he
        obtain ⟨c,hc⟩ := he
        refine LocalizedModule.mk_eq.mpr ⟨v * c,?_⟩
        rw [mul_smul,mul_smul]
        apply sub_eq_zero.mp
        rw [← smul_sub]
        apply h.1
        change f.hom _ = _
        simp only [Submonoid.smul_def, map_sub]
        rw [map_smul f.hom c.val, map_smul f.hom c.val, map_smul f.hom t.val, map_smul f.hom s.val]
        exact sub_eq_zero.mpr hc
  · intro y
    induction y using LocalizedModule.induction_on with
    | _ y t =>
      obtain ⟨a,ha⟩ := h.2 y
      refine ⟨LocalizedModule.mk a (v * t),?_⟩
      rw [LocalizedModule.map_mk,ha]
      exact LocalizedModule.mk_cancel_common_left v t y

theorem stalk_iso (h : ∃ b ∈ x.asIdeal.primeCompl, Clears f b) :
    IsIso ((atPrime x).map (tilde.map f)) := by
  obtain ⟨b,hb,h⟩ := h
  obtain ⟨hi,hs⟩ := localize f x hb h
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro a a' ha
    obtain ⟨a,rfl⟩ := (toGerms x M).surjective a
    obtain ⟨a',rfl⟩ := (toGerms x M).surjective a'
    rw [toGerms_map,toGerms_map] at ha
    exact congrArg _ (hi ((toGerms x N).injective ha))
  · intro y
    obtain ⟨y,rfl⟩ := (toGerms x N).surjective y
    obtain ⟨a,rfl⟩ := hs y
    exact ⟨_,toGerms_map x f a⟩

theorem iso_on (V : (Spec A).Opens)
    (h : ∀ x : PrimeSpectrum A, x ∈ V → ∃ b ∈ x.asIdeal.primeCompl, Clears f b) :
    IsIso ((on V).map f) :=
  SingleMark.on_open V _ fun p hp => stalk_iso f p (h p hp)

theorem zero_on (V : (Spec A).Opens) (M : ModuleCat.{0} A)
    (h : ∀ x : PrimeSpectrum A, x ∈ V →
      ∃ b ∈ x.asIdeal.primeCompl, ∀ a : M, b • a = 0) :
    IsZero ((on V).obj M) := by
  have e : IsIso ((on V).map (0 : M ⟶ M)) := by
    apply iso_on
    intro p hp
    obtain ⟨b,hb,he⟩ := h p hp
    exact ⟨b,hb,fun a _ => he a,fun y => ⟨0,(he y).symm⟩⟩
  rw [Functor.map_zero] at e
  rw [IsZero.iff_id_eq_zero]
  exact (cancel_epi (0 : (on V).obj M ⟶ (on V).obj M)).mp (by simp)


end IsoComm.V23.BaseOpen
