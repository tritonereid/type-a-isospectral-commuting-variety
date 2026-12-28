import Proof.V23SheafFinite
import Proof.V19CovCoherent

/-! # Cohomology sheaves of the affine realization -/

noncomputable section
namespace IsoComm.V23.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open V19 V19.Hyper
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
attribute [local instance] HasDerivedCategory.standard

variable {R : CommRingCat.{0}}

/-- The termwise associated sheaf functor on the derived category. -/
def realize (R : CommRingCat.{0}) : D R ⥤ DerivedCategory (Spec R).Modules :=
  (tilde.functor R).mapDerivedCategory

def sheafify (K : Complex R) : CochainComplex (Spec R).Modules ℤ :=
  ((tilde.functor R).mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingUpNat)

def realizeIso (K : Complex R) : (realize R).obj (image K) ≅ Q.obj (sheafify K) :=
  (tilde.functor R).mapDerivedCategoryFactors.app _

/-- On each cohomology object, realization is the ordinary associated sheaf. -/
def cohomology (K : Complex R) (a : ℤ) :
    (homologyFunctor _ a).obj (Q.obj (sheafify K)) ≅
      tilde ((homologyFunctor _ a).obj (image K)) :=
  (homologyFunctorFactors _ a).app _ ≪≫
   ((K.extend ComplexShape.embeddingUpNat).sc a).mapHomologyIso (tilde.functor R) ≪≫
    (tilde.functor R).mapIso ((homologyFunctorFactors _ a).app _).symm

/-- On our noetherian schemes a coherent module is a finitely presented
sheaf of modules. This predicate uses mathlib's local presentations. -/
def coherent (X : DerivedCategory (Spec R).Modules) (d : ℕ) : Prop :=
  X.IsGE 0 ∧ X.IsLE (d : ℤ) ∧
    ∀ i : ℤ, ((homologyFunctor _ i).obj X).IsFinitePresentation

theorem transfer (K : Complex R) {d : ℕ} (h : BoundedCoherent (image K) d) :
    coherent (Q.obj (sheafify K)) d := by
  refine ⟨(isGE_iff _ _).mpr fun a ha => ?_, (isLE_iff _ _).mpr fun a ha => ?_,fun a => ?_⟩
  · exact ((tilde.functor R).map_isZero ((isGE_iff _ _).mp h.1 a ha)).of_iso (cohomology K a)
  · exact ((tilde.functor R).map_isZero ((isLE_iff _ _).mp h.2.1 a ha)).of_iso (cohomology K a)
  · have := h.2.2 a
    exact (SheafOfModules.isFinitePresentation _).prop_of_iso (cohomology K a).symm
      (finite_sheaf _)

end IsoComm.V23.Affine
