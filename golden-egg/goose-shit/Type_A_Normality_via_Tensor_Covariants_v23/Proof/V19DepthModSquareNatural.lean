import Proof.V19DepthModSquareUnit

/-! # Naturality of the canonical pullback on affine sections -/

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


abbrev P (p : Y ⟶ X) (M : X.Modules) := (Scheme.Modules.pullback p).obj M

variable {R' S' : CommRingCat.{0}}
    {a' : Spec R' ⟶ X} {b' : Spec S' ⟶ Y}
    [IsOpenImmersion a'] [IsOpenImmersion b']
    {f' : Spec S' ⟶ Spec R'} (w' : b' ≫ p = f' ≫ a')
    {g : R ⟶ R'} {j : S ⟶ S'}
    [IsOpenImmersion (Spec.map g)] [IsOpenImmersion (Spec.map j)]
    (h : Spec.map g ≫ a = a') (k : Spec.map j ≫ b = b')

lemma pull_natural (x : Sec a M) :
    openStep (P p M) k ((restrictMap w M).app ⊤ x) =
      (restrictMap w' M).app ⊤ (openStep M h x) := by
  rw [openStep_apply,openStep_apply,restrictMap_app,restrictMap_app]
  have H := ((pullbackPushforwardAdjunction p).unit.app M).mapPresheaf.naturality
    (homOfLE (range_mono h)).op

  change M.presheaf.map _ ≫ ((pullbackPushforwardAdjunction p).unit.app M).app _ =
    ((pullbackPushforwardAdjunction p).unit.app M).app _ ≫
       ((pushforward p).obj (P p M)).presheaf.map _ at H
  rw [pushforward_obj_presheaf_map] at H
  unfold along
  erw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
    ← Category.assoc,H,Category.assoc,Category.assoc,
    ← (P p M).presheaf.map_comp,← (P p M).presheaf.map_comp]
  rfl

end IsoComm.V19.Hilb.Affine
