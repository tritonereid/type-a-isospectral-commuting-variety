import Proof.V23PushforwardDerived

/-! # Exact transport of a derived image along a scheme isomorphism

Direct image by an isomorphism is an equivalence of module categories.
Termwise transport of a derived image therefore computes the derived
direct image along the composite, using the same injective resolution.
-/

noncomputable section
namespace IsoComm.V23.Swap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules CategoryTheory.Functor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 115000
open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

open V19.Cech

variable {X Y Z : Scheme.{0}} (e : X ≅ Y)

/-- Direct image by an isomorphism, with inverse given by the inverse map. -/
def moduleEquivalence : X.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk (pushforward e.hom) (pushforward e.inv)
    (pushforwardComp e.hom e.inv ≪≫ pushforwardCongr e.hom_inv_id ≪≫ pushforwardId X).symm
    (pushforwardComp e.inv e.hom ≪≫ pushforwardCongr e.inv_hom_id ≪≫ pushforwardId Y)

theorem pushEquivalence : (pushforward e.hom).IsEquivalence :=
  inferInstanceAs (moduleEquivalence e).functor.IsEquivalence

attribute [local instance] pushEquivalence

/-- Exact direct image on the derived category. -/
def transport : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules :=
  (pushforward e.hom).mapDerivedCategory

def transportIso (K : CochainComplex X.Modules ℤ) :
    (transport e).obj (Q.obj K) ≅
      Q.obj (((pushforward e.hom).mapHomologicalComplex _).obj K) :=
  (pushforward e.hom).mapDerivedCategoryFactors.app K

/-- Right derived direct image along a composite with an isomorphism. -/
def composite (p : Z ⟶ X) (M : Z.Modules) :
    (transport e).obj (Balance.onSingle (pushforward p) M) ≅
      Balance.onSingle (pushforward (p ≫ e.hom)) M := by
  let I := injectiveResolution M
  exact (transport e).mapIso (Balance.injectiveComparison (pushforward p) I).symm ≪≫
    transportIso e _ ≪≫
    Q.mapIso ((Functor.mapHomologicalComplexCompIso (pushforwardComp p e.hom)
      (.up ℤ)).app I.cochainComplex) ≪≫
    Balance.injectiveComparison (pushforward (p ≫ e.hom)) I

end IsoComm.V23.Swap
