import Proof.V19DepthModSquare

/-! # Affine pullbacks of sections are compatible with restrictions -/

noncomputable section
namespace IsoComm.V19.Hilb.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {R S T : CommRingCat.{0}} {X Y : Scheme.{0}}

variable {a : Spec R ⟶ X} {b : Spec S ⟶ Y} [IsOpenImmersion a] [IsOpenImmersion b]
  {p : Y ⟶ X} {f : Spec S ⟶ Spec R} (w : b ≫ p = f ≫ a)
  (M : X.Modules)


lemma restrict_app (a : Spec R ⟶ X) [IsOpenImmersion a] {N : X.Modules} (φ : M ⟶ N)
    (V : (Spec R).Opens) : ((restrictFunctor a).map φ).app V = φ.app (a ''ᵁ V) := rfl

lemma restrictMap_app : (restrictMap w M).app ⊤ =
    ((pullbackPushforwardAdjunction p).unit.app M).app (a ''ᵁ ⊤) ≫
      along ((Scheme.Modules.pullback p).obj M) (square_sub w) := by
  rw [restrictMap_eq,Adjunction.homEquiv_counit,Hom.comp_app,restrict_app,
    restrictAdjunction_counit_app_app,Adjunction.comp_unit_app,Hom.comp_app,
    Hom.comp_app,pushforward_map_app,restrictAdjunction_unit_app_app]
  unfold squareIso
  simp only [Iso.trans_hom,NatTrans.comp_app,Hom.comp_app,pushforwardComp_hom_app_app,
    pushforwardCongr_hom_app_app,Iso.symm_hom,pushforwardComp_inv_app_app,
    pushforward_obj_presheaf_map,Category.comp_id,Category.assoc]
  erw [Category.id_comp]
  dsimp only [CategoryTheory.Functor.comp_obj]
  simp only [restrict_map ((Scheme.Modules.pullback p).obj M) b]
  erw [← ((Scheme.Modules.pullback p).obj M).presheaf.map_comp,
    ← ((Scheme.Modules.pullback p).obj M).presheaf.map_comp]
  rfl

end IsoComm.V19.Hilb.Affine
