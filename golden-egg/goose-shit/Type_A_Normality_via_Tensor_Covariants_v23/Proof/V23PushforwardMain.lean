import Proof.V23DirectComparison
import Proof.V23PushforwardCech
import Proof.V23PushforwardDerived
import Proof.V23PushforwardSections

/-!
# Derived pushforward computed by a finite affine cover

For a morphism to an affine scheme we use the actual right derived functor
of direct image on modules. The result preserves morphisms, so it also
preserves any specified family of input operators.
-/
noncomputable section
namespace IsoComm.V19.Cech.Direct
open AlgebraicGeometry CategoryTheory HomologicalComplex PrimeSpectrum Nerve Hyper
open IsoComm.V23.Affine
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 90000

variable {R : CommRingCat.{0}} {X : Scheme.{0}} (p : X ⟶ Spec R)
  {t : ℕ} (U : Fin t → X.Opens) {M N : X.Modules} [M.IsQuasicoherent]
  [N.IsQuasicoherent] (I : InjectiveResolution M)
  (hc : (⊤ : X.Opens) ≤ iSup U) (hf : affineFaces ⊤ U)

include hc hf in
theorem localizing_image : Localizing (imageComplex p I) := by
  intro r i
  let Z : (Spec R).Opens := basicOpen r
  let k : p ⁻¹ᵁ Z ≤ p ⁻¹ᵁ ⊤ := le_top
  have hc' := k.trans hc
  have hf' := affineFaces_principal (coeff p ⊤) U r (principal_preimage p r) hf
  have sq := compareH_res (coeff p ⊤) (coeff p Z) U I hc hf hc' hf' k (coeff_res p Z) i
  have hl := localization_square (R := R) r _ _ sq.w
    (cech_local _ _ U M k (coeff_res p Z) r (principal_preimage p r) hf i)
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (.up ℕ) i
  exact localization_square (R := R) r (H.mapIso (pushSectionsComplex p ⊤ I.cocomplex))
    (H.mapIso (pushSectionsComplex p Z I.cocomplex))
    (H.map_commSq (pushSections_res p Z I.cocomplex)).w hl

def pushIso (hc : (⊤ : X.Opens) ≤ iSup U) (hf : affineFaces ⊤ U) :
    (applyTilde R).obj (image (cochains (coeff p ⊤) U M)) ≅ push p M :=
  (applyTilde R).mapIso (compare (coeff p ⊤) U I hc hf ≪≫
    (imageFunctor R).mapIso (pushSectionsComplex p ⊤ I.cocomplex)) ≪≫
      imageIso p I (localizing_image p U I hc hf)

variable {I} {J : InjectiveResolution N} {f : M ⟶ N}

theorem pushIso_natural (φ : InjectiveResolution.Hom I J f) :
    CommSq ((applyTilde R).map (imageMap (mapDerived (sectionMap (toCube (coeff p ⊤) U f)))))
      (pushIso p U I hc hf).hom (pushIso p U J hc hf).hom
      (Balance.singleMap (Scheme.Modules.pushforward p) f) := by
  have a := compare_natural (coeff p ⊤) U hc hf φ
  have b := (imageFunctor R).map_commSq (CommSq.mk
    ((NatIso.mapHomologicalComplex (pushSectionsIso p ⊤) _).hom.naturality φ.hom))
  have c := imageIso_natural p φ (localizing_image p U I hc hf) (localizing_image p U J hc hf)
  exact ((applyTilde R).map_commSq (a.vert_comp b)).vert_comp c

end IsoComm.V19.Cech.Direct
