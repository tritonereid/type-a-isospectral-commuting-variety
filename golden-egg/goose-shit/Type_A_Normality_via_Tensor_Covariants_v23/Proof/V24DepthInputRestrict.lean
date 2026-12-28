import Proof.V24AffSections
import Proof.V24Restricted
import Proof.V23LocalSupportMain
import Proof.V23GeometricInjective

/-!
# Localization of the individual derived functors with support

This comparison works for all module sheaves on schemes. An open
restriction takes the chosen injective resolution to an injective
resolution. We can therefore use the natural support square termwise.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
open AlgebraicGeometry Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
  [EnoughInjectives C] [EnoughInjectives D] (F : C ⥤ D) [F.Additive]
  [F.PreservesInjectiveObjects] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C ⥤ C) (H : D ⥤ D) [G.Additive] [H.Additive]

def compare (e : G ⋙ F ≅ F ⋙ H) (M : C) (a : ℕ) :
    F.obj ((G.rightDerived a).obj M) ≅ (H.rightDerived a).obj (F.obj M) := by
  let I := injectiveResolution M
  let J := AffineDerived.mapResolution F I
  let K := (G.mapHomologicalComplex _).obj I.cocomplex
  let f := (NatIso.mapHomologicalComplex e (.up ℕ)).app I.cocomplex
  exact F.mapIso (I.isoRightDerivedObj G a) ≪≫
    ((K.sc a).mapHomologyIso F).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ a).mapIso f ≪≫
    (J.isoRightDerivedObj H a).symm
end

variable {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j]
  (V : Y.Opens) (M : Y.Modules) (a : ℕ)

def restrict_derived :
    (((Support.supported V).rightDerived a).obj M).restrict j ≅
      ((Support.supported (j ⁻¹ᵁ V)).rightDerived a).obj (M.restrict j) := by
  have : (restrictFunctor j).PreservesInjectiveObjects :=
    ⟨fun {_} h => V19.Hilb.Geometric.inj_restrict j _⟩
  exact compare (restrictFunctor j) _ _ (Support.restrictSupport j V) M a

theorem zero_on_open (p : X) (W : X.Opens) (hW : j ⁻¹ᵁ V = W)
    (h : IsZero ((Support.linearStalk p).obj
      (((Support.supported W).rightDerived a).obj (M.restrict j)))) :
    IsZero ((Support.linearStalk (j p)).obj (((Support.supported V).rightDerived a).obj M)) := by
  subst W
  have hz := h.of_iso ((Support.linearStalk p).mapIso (restrict_derived j V M a))
  let e := (restrictStalkNatIso j p).app (((Support.supported V).rightDerived a).obj M)
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (e.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp
      (ModuleCat.isZero_iff_subsingleton.mp hz))


end IsoComm.V23.DepthInput
