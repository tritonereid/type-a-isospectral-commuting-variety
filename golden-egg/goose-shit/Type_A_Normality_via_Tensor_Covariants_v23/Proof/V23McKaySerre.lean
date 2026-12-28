import Proof.V23McKayBasic
import Proof.V23McKayWide
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Bounded complexes with cohomology in a wide subcategory

The full subcategory defined by a cohomology condition is triangulated
and stable under retracts. The finite modules over a left noetherian
ring furnish the Serre class used for the affine side.
-/

noncomputable section
namespace IsoComm.V23.McKay
open CategoryTheory CategoryTheory.Limits DerivedCategory
open scoped ZeroObject
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 420000

variable {C : Type 1} [Category.{0} C] [Abelian C] (P : ObjectProperty C)

def cohomologyIn : ObjectProperty (DerivedCategory C) :=
  fun Y => ∀ i : ℤ, P ((DerivedCategory.homologyFunctor C i).obj Y)

def bounded : ObjectProperty (DerivedCategory C) :=
  TStructure.t.plus ⊓ (TStructure.t.minus ⊓ cohomologyIn P)

def source : ObjectProperty (DerivedCategory.Plus C) :=
  (bounded P).inverseImage DerivedCategory.Plus.ι

variable [Wide P]

instance : (cohomologyIn P).IsStableUnderRetracts where
  of_retract r hY i :=
    Wide.of_retract P (r.map (homologyFunctor C i)) (hY i)

instance : (cohomologyIn P).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, fun i =>
    P.prop_of_isZero ((homologyFunctor C i).map_isZero (isZero_zero _))⟩

instance : (cohomologyIn P).IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift := fun X hX i =>
        P.prop_of_iso (((homologyFunctor C 0).shiftIso n i (n+i) rfl).app X).symm
          (hX (n+i)) }

instance : (cohomologyIn P).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ i =>
    Wide.middle P (HomologySequence.exact₁ T hT (i-1) i) (HomologySequence.exact₂ T hT i)
      (HomologySequence.exact₃ T hT i (i+1)) (h₃ (i-1)) (h₁ i) (h₃ i) (h₁ (i+1))

instance : (cohomologyIn P).IsTriangulated where

instance : (bounded P).IsTriangulated := by
  unfold bounded
  infer_instance

instance : (bounded P).IsStableUnderRetracts where
  of_retract {X Y} r hY := by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩,h⟩ := hY
    exact ⟨⟨a,(isGE_iff X a).mpr fun i hi =>
      ObjectProperty.prop_of_mono (IsZero (C:=C)) (r.map (homologyFunctor C i)).i
        ((isGE_iff Y a).mp ha i hi)⟩,
      ⟨b,(isLE_iff X b).mpr fun i hi =>
        ObjectProperty.prop_of_mono (IsZero (C:=C)) (r.map (homologyFunctor C i)).i
          ((isLE_iff Y b).mp hb i hi)⟩,
      (cohomologyIn P).prop_of_retract r h⟩

instance : (source P).IsTriangulated := by
  unfold source
  infer_instance

instance : (source P).IsStableUnderRetracts := by
  unfold source
  infer_instance

lemma bounded_single_iff (X : C) (n : ℤ) :
    bounded P ((DerivedCategory.singleFunctor C n).obj X) ↔ P X := by
  let e := (singleFunctorCompHomologyFunctorIso C n).app X
  refine ⟨fun h => P.prop_of_iso e (h.2.2 n), fun h =>
    ⟨⟨n,inferInstance⟩,⟨n,inferInstance⟩,fun i => ?_⟩⟩
  rcases lt_trichotomy i n with hi|rfl|hi
  · exact P.prop_of_isZero (isZero_of_isGE _ n i hi)
  · exact P.prop_of_iso e.symm h
  · exact P.prop_of_isZero (isZero_of_isLE _ n i hi)

lemma source_origin_iff (X : C) : source P (origin X) ↔ P X := bounded_single_iff P X 0

variable (A : Type) [Ring A]

def finite : ObjectProperty (ModuleCat.{0} A) := fun M => Module.Finite A M

instance [IsNoetherianRing A] : (finite A).IsSerreClass where
  exists_zero := ⟨0, isZero_zero _, by
    have : Subsingleton (0 : ModuleCat A) := ModuleCat.subsingleton_of_isZero (isZero_zero _)
    exact (inferInstanceAs (Module.Finite A (0 : ModuleCat A)))⟩
  prop_of_mono {M N} f _ hN := by
    have : Module.Finite A N := hN
    exact Module.Finite.of_injective f.hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  prop_of_epi {M N} f _ hM := by
    have : Module.Finite A M := hM
    exact Module.Finite.of_surjective f.hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have : Module.Finite A S.X₁ := h₁
    have : Module.Finite A S.X₃ := h₃
    exact Module.Finite.of_exact
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact)
      ((ModuleCat.epi_iff_surjective _).mp hS.epi_g)

lemma finiteBounded_eq : finiteBounded A = bounded (finite A) := rfl

instance [IsNoetherianRing A] : (finiteBounded A).IsTriangulated := by
  rw [finiteBounded_eq]
  infer_instance

instance [IsNoetherianRing A] : (finiteBounded A).IsStableUnderRetracts := by
  rw [finiteBounded_eq]
  infer_instance

end IsoComm.V23.McKay
