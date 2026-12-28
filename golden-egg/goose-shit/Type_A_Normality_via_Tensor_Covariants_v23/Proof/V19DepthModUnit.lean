import Proof.V19DepthModPull

/-! # Canonical affine extension on sections and its unit -/

noncomputable section
namespace IsoComm.V19.Hilb.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {R S T : CommRingCat.{0}} {X Y : Scheme.{0}}

variable {F : (Spec R).Modules ⥤ (Spec S).Modules}
    {f : R ⟶ S} (adj : F ⊣ pushforward (Spec.map f))
    (M : (Spec R).Modules) [M.IsQuasicoherent]

/-- Affine scalar extension computes the actual inverse image of the sheaf. -/
def toPull :
    tilde ((ModuleCat.extendScalars f.hom).obj (sect M)) ≅ F.obj M :=
  (affineIso adj).app (sect M) ≪≫ F.mapIso (asIso M.fromTildeΓ)

def sectionIso :
    (ModuleCat.extendScalars f.hom).obj (sect M) ≅ sect (F.obj M) :=
  tilde.isoTop _ ≪≫ moduleSpecΓFunctor.mapIso (toPull adj M)

lemma toPull_unit :
    (extendedAdj (f:=f)).homEquiv _ _ (toPull adj M).hom =
      moduleSpecΓFunctor.map (adj.unit.app M) := by
  change (extendedAdj (f:=f)).homEquiv _ _
      ((affineIso adj).hom.app (sect M) ≫ F.map (tilde.adjunction.counit.app M)) = _
  rw [Adjunction.homEquiv_naturality_right,affineIso,
    Adjunction.homEquiv_leftAdjointUniq_hom_app,Adjunction.comp_unit_app,
    Category.assoc,CategoryTheory.Functor.comp_map,
    ← CategoryTheory.Functor.map_comp]
  erw [← adj.unit.naturality (tilde.adjunction.counit.app M),
    CategoryTheory.Functor.id_map,CategoryTheory.Functor.map_comp,
    ← Category.assoc,tilde.adjunction.right_triangle_components M,Category.id_comp]
  rfl

lemma section_unit :
    (ModuleCat.extendRestrictScalarsAdj f.hom).homEquiv _ _ (sectionIso adj M).hom =
      moduleSpecΓFunctor.map (adj.unit.app M) ≫ (pushIso f).hom.app _ := by
  apply (cancel_mono ((pushIso f).inv.app _)).mp
  rw [Category.assoc,Iso.hom_inv_id_app]
  erw [Category.comp_id,← toPull_unit adj M,
    extendedAdj,Adjunction.homEquiv_ofNatIsoRight_apply,Adjunction.comp_homEquiv,
    Equiv.trans_apply,Adjunction.homEquiv_unit (adj:=tilde.adjunction)]
  rfl

omit [M.IsQuasicoherent] in
def unitMap : sect M →ₛₗ[f.hom] sect (F.obj M) where
  toFun x := (moduleSpecΓFunctor.map (adj.unit.app M)) x
  map_add' x y := map_add (moduleSpecΓFunctor.map (adj.unit.app M)).hom x y
  map_smul' r x := by
    refine (map_smul (moduleSpecΓFunctor.map (adj.unit.app M)).hom r x).trans ?_
    exact push_scalar f (F.obj M) r _

open scoped ChangeOfRings

theorem section_one (x : sect M) :
    (sectionIso adj M).hom ((1 : S) ⊗ₜ[R,f.hom] x) = unitMap adj M x :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (section_unit adj M)) x

end IsoComm.V19.Hilb.Affine
