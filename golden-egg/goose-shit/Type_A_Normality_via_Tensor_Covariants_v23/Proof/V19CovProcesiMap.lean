import Proof.V19CovProcesiMain

/-!
# Pullback by a morphism over the base on the direct image algebra
-/

noncomputable section
namespace IsoComm.V19.Hilb.Procesi
open AlgebraicGeometry CategoryTheory
open Hilb.Affine Scheme.Modules Glued
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (i : X ⟶ Y) (α : X ⟶ X) (e : α ≫ i = i)

include e in
lemma over_stable (U : Y.Opens) : i ⁻¹ᵁ U ≤ α ⁻¹ᵁ i ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage,e]

abbrev overPull (e : α ≫ i = i) (U : Y.Opens) :
    Γ(X, i ⁻¹ᵁ U) ⟶ Γ(X, i ⁻¹ᵁ U) :=
  α.appLE _ _ (over_stable i α e U)

lemma overPull_scalar (U : Y.Opens) :
    i.app U ≫ overPull i α e U = i.app U := by
  rw [overPull,← Scheme.Hom.comp_appLE]
  exact (congr_appLE e U _ _ le_rfl).trans (Scheme.Hom.appLE_eq_app _)

lemma overPull_natural {U V : Y.Opens} (h : i ⁻¹ᵁ V ≤ i ⁻¹ᵁ U) :
    X.presheaf.map (homOfLE h).op ≫ overPull i α e V =
      overPull i α e U ≫ X.presheaf.map (homOfLE h).op := by
  rw [overPull,overPull,Scheme.Hom.map_appLE,Scheme.Hom.appLE_map]

def overMap (e : α ≫ i = i) : direct i ⟶ direct i where
  val.app U := ModuleCat.ofHom (X := Γ(direct i, U.unop)) (Y := Γ(direct i, U.unop)) (R:=Γ(Y, U.unop))
   ({ toFun := fun x => overPull i α e U.unop x
      map_add' := map_add (overPull i α e U.unop).hom
      map_smul' := fun r x => by
        have h := DFunLike.congr_fun
          (congrArg CommRingCat.Hom.hom (overPull_scalar i α e U.unop)) r
        exact (map_mul (overPull i α e U.unop).hom (i.app _ r) x).trans
          (congrArg (· * overPull i α e U.unop x) h) } : Γ(direct i, U.unop) →ₗ[Γ(Y, U.unop)] Γ(direct i, U.unop))
  val.naturality := by
    intro U V φ
    ext x
    have h : i ⁻¹ᵁ V.unop ≤ i ⁻¹ᵁ U.unop := ((TopologicalSpace.Opens.map i.base).map φ.unop).le
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (overPull_natural i α e h)) x

lemma overMap_app (U : Y.Opens) (x : Γ(direct i, U)) :
    (overMap i α e).app U x = overPull i α e U x := rfl

lemma overMap_id : overMap i (𝟙 X) (Category.id_comp i) = 𝟙 _ := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  change (overPull i (𝟙 X) (Category.id_comp i) U) x = x
  have h : overPull i (𝟙 X) (Category.id_comp i) U = 𝟙 _ := by
    rw [overPull,Scheme.Hom.appLE,Scheme.Hom.id_app,Category.id_comp]
    exact X.presheaf.map_id _
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) x

lemma overMap_comp (β : X ⟶ X) (d : β ≫ i = i) :
    overMap i (α ≫ β) (by rw [Category.assoc,d,e]) =
      overMap i β d ≫ overMap i α e := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  have h : overPull i β d U ≫ overPull i α e U =
      overPull i (α ≫ β) (by rw [Category.assoc,d,e]) U :=
    Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h.symm) x

lemma overMap_congr {β : X ⟶ X} (h : α = β) (d : β ≫ i = i) :
    overMap i α e = overMap i β d := by subst β; rfl

end IsoComm.V19.Hilb.Procesi
