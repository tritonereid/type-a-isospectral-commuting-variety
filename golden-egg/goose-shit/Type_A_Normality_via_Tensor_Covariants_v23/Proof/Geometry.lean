import Proof.Converse
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-!
# Theorem 1.1 on the coordinate rings of all complex points

For an affine integral scheme, integral closedness of its coordinate ring
is equivalent to normality of every stalk. The restriction statement is
invariant under a coordinate ring isomorphism carrying the two families of
eigenvalue coordinates. We use both comparisons on the complete ordered
commuting locus and on its traceless locus.
-/

noncomputable section
open AlgebraicGeometry
namespace IsoComm

/-- Every local ring of the affine scheme is an integrally closed domain. -/
def NormalStalks (A : Type*) [CommRing A] : Prop :=
  ∀ p : PrimeSpectrum A, IsDomain ((Spec.structureSheaf A).presheaf.stalk p) ∧
    IsIntegrallyClosed ((Spec.structureSheaf A).presheaf.stalk p)

section
variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    {ι : Type*} [Finite ι]

theorem normalStalks_iff : NormalStalks A ↔ IsIntegrallyClosed A := by
  constructor
  · intro h
    apply IsIntegrallyClosed.of_localization_maximal
    intro P _ hP
    let p : PrimeSpectrum A := ⟨P,hP.isPrime⟩
    have : IsIntegrallyClosed ((structurePresheafInCommRingCat A).stalk p) := (h p).2
    exact IsIntegrallyClosed.of_equiv (StructureSheaf.stalkIso A p).symm.toRingEquiv
  intro h p
  let e := (StructureSheaf.stalkIso A p).toRingEquiv
  have : IsIntegrallyClosed (Localization.AtPrime p.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ _ p.asIdeal.primeCompl_le_nonZeroDivisors
  exact ⟨Function.Injective.isDomain e.symm e.symm.injective, IsIntegrallyClosed.of_equiv e⟩

variable {a b : ι → A}

theorem Extension.transport (h : Extension a b) (e : A ≃+* B) (ha : Function.Injective a) :
    Extension (e ∘ a) (e ∘ b) := by
  apply extension_of_fractions _ _ (e.injective.comp ha)
  intro z hz
  let f : FractionRing A ≃+* FractionRing B := IsFractionRing.ringEquivOfRingEquiv e
  have hf (s : A) : f (algebraMap A (FractionRing A) s) = algebraMap B (FractionRing B) (e s) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
  have hreg : RegularOn (noTriple a b) (f.symm z) := by
    intro P hp hu
    let Q := Ideal.comap e.symm.toRingHom P
    have hQ : noTriple (e ∘ a) (e ∘ b) Q := by
      intro i j k hij hik hjk he
      exact hu i j k hij hik hjk (by simpa [Q,Ideal.mem_comap] using he)
    obtain ⟨s,hs,r,hr⟩ := hz Q (Ideal.comap_isPrime _ _) hQ
    refine ⟨e.symm s,hs,e.symm r,f.injective ?_⟩
    rw [map_mul,hf,hf,e.apply_symm_apply,e.apply_symm_apply,f.apply_symm_apply,hr]
  obtain ⟨r,hr⟩ := fractions_of_extension ha h _ hreg
  exact ⟨e r,by rw [← hf,hr,f.apply_symm_apply]⟩

theorem extension_equiv_iff (e : A ≃+* B) (ha : Function.Injective a) :
    Extension (e ∘ a) (e ∘ b) ↔ Extension a b := by
  refine ⟨fun h => ?_,fun h => h.transport e ha⟩
  have h' := h.transport e.symm (e.injective.comp ha)
  simpa only [Function.comp_def,e.symm_apply_apply] using h'

end

namespace Points

variable {n : ℕ}

/-- First ordered coordinates as polynomial functions on the full set of points. -/
def coordA {S : Type*} (q : S → Point n) (i : Fin n) : polynomialFunctions q :=
  ⟨fun p => (q p).a i,Algebra.subset_adjoin (.inr (.inr (.inl ⟨i,rfl⟩)))⟩

/-- Second ordered coordinates on the same set. -/
def coordB {S : Type*} (q : S → Point n) (i : Fin n) : polynomialFunctions q :=
  ⟨fun p => (q p).b i,Algebra.subset_adjoin (.inr (.inr (.inr ⟨i,rfl⟩)))⟩

theorem extension_GL (n : ℕ) :
    Extension (coordA (id : Point n → Point n)) (coordB id) ↔ Extension (@eigA n) (@eigB n) := by
  have A : coordA (id : Point n → Point n) = (pointEquiv n).toRingEquiv ∘ eigA := by
    funext i
    apply Subtype.ext
    funext p
    exact (Density.atPoint_a p i).symm
  have B : coordB (id : Point n → Point n) = (pointEquiv n).toRingEquiv ∘ eigB := by
    funext i
    apply Subtype.ext
    funext p
    exact (Density.atPoint_b p i).symm
  have : IsDomain (PointCoord n) :=
    Function.Injective.isDomain (pointEquiv n).symm (pointEquiv n).symm.injective
  rw [A,B]
  exact extension_equiv_iff (pointEquiv n).toRingEquiv (eigA_injective n)

theorem extension_SL (hn : 0 < n) :
    Extension (coordA (Subtype.val : SLPoint n → Point n)) (coordB Subtype.val) ↔
      Extension (@eigASL n) (@eigBSL n) := by
  have A : coordA (Subtype.val : SLPoint n → Point n) =
      (slPointEquiv hn).toRingEquiv ∘ eigASL := by
    funext i
    apply Subtype.ext
    funext p
    exact ((slPointEquiv_apply hn (eigA i) p).trans (Density.atPoint_a _ _)).symm
  have B : coordB (Subtype.val : SLPoint n → Point n) =
      (slPointEquiv hn).toRingEquiv ∘ eigBSL := by
    funext i
    apply Subtype.ext
    funext p
    exact ((slPointEquiv_apply hn (eigB i) p).trans (Density.atPoint_b _ _)).symm
  have : IsDomain (SLPointCoord n) :=
    Function.Injective.isDomain (slPointEquiv hn).symm (slPointEquiv hn).symm.injective
  rw [A,B]
  exact extension_equiv_iff (slPointEquiv hn).toRingEquiv (eigASL_injective n)

end Points

open Points

/-- A formulation using only the coordinate rings of the full point sets,
normality of all stalks and the two structure sheaf restriction maps. -/
def GeometricMain (n : ℕ) : Prop :=
  NormalStalks (PointCoord n) ∧ NormalStalks (SLPointCoord n) ∧
    Extension (coordA (id : Point n → Point n)) (coordB id) ∧
    Extension (coordA (Subtype.val : SLPoint n → Point n)) (coordB Subtype.val)

theorem geometricMain_iff {n : ℕ} (hn : 0 < n) : GeometricMain n ↔ Main n := by
  have : IsDomain (PointCoord n) :=
    Function.Injective.isDomain (pointEquiv n).symm (pointEquiv n).symm.injective
  have : IsDomain (SLPointCoord n) :=
    Function.Injective.isDomain (slPointEquiv hn).symm (slPointEquiv hn).symm.injective
  rw [GeometricMain,normalStalks_iff,normalStalks_iff,
    normal_pointCoord_iff,normal_slPointCoord_iff hn,extension_GL,extension_SL hn,Main]

theorem theorem11_iff_geometric : Theorem11 ↔ ∀ n, 0 < n → GeometricMain n :=
  ⟨fun h n hn => (geometricMain_iff hn).mpr (h n hn),
   fun h n hn => (geometricMain_iff hn).mp (h n hn)⟩

end IsoComm
