import Proof.V23GeometricRecognition

/-! # A chart isomorphism as a map to the direct image -/

noncomputable section
namespace IsoComm.V19.Hilb.Affine.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules Glued
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000

variable {X : Scheme.{0}} {R : CommRingCat.{0}}
    {M : X.Modules} {V : ModuleCat R} (a : Spec R ⟶ X) [IsOpenImmersion a]

lemma adjunct_top (p : M ⟶ direct a V) (x : Sec a M) :
    p.app (a ''ᵁ ⊤) x =
      along (direct a V) le_top ((((restrictAdjunction a).homEquiv M (tilde V)).symm p).app ⊤ x) := by
  rw [Adjunction.homEquiv_counit,Hom.comp_app,restrictAdjunction_counit_app_app]
  unfold along direct
  erw [pushforward_obj_presheaf_map,← ConcreteCategory.comp_apply,Category.assoc,
    ← (tilde V).presheaf.map_comp]
  change _ = (p.app (a ''ᵁ ⊤) ≫ (tilde V).presheaf.map (𝟙 _)) x
  rw [(tilde V).presheaf.map_id]
  rfl

lemma fromTilde_gen (L : (Spec R).Modules) (x : sect L) :
    L.fromTildeΓ.app ⊤ (gen (sect L) x) = x :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (tilde.adjunction.right_triangle_components L)) x

variable [M.IsQuasicoherent] (e : Sec a M ≃ₗ[R] V)

def attachIso : M.restrict a ≅ tilde V :=
  (asIso (M.restrict a).fromTildeΓ).symm ≪≫ (tilde.functor R).mapIso e.toModuleIso

lemma attachIso_top (x : Sec a M) :
    (attachIso a e).hom.app ⊤ x = gen V (e x) := by
  have h : (M.restrict a).fromTildeΓ ≫ (attachIso a e).hom =
      tilde.map e.toModuleIso.hom := by
    rw [attachIso,Iso.trans_hom,Iso.symm_hom,asIso_inv,IsIso.hom_inv_id_assoc]
    rfl
  have hx := congrArg (fun u : tilde (Sec a M) ⟶ tilde V =>
    u.app ⊤ (gen (Sec a M) x)) h
  refine (congrArg ((attachIso a e).hom.app ⊤) (fromTilde_gen (M.restrict a) x).symm).trans ?_
  refine hx.trans ?_
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (tilde.toTildeΓNatIso.hom.naturality e.toModuleIso.hom).symm) x

def attach : M ⟶ direct a V :=
  (restrictAdjunction a).homEquiv M (tilde V) (attachIso a e).hom

theorem attach_top (x : Sec a M) :
    (attach a e).app (a ''ᵁ ⊤) x = along (direct a V) le_top (gen V (e x)) := by
  rw [adjunct_top,attach,Equiv.symm_apply_apply,attachIso_top]

lemma attach_restrict : IsIso ((restrictFunctor a).map (attach a e)) := by
  have h : (restrictFunctor a).map (attach a e) ≫ (restrictAdjunction a).counit.app (tilde V) =
      (attachIso a e).hom :=
    ((restrictAdjunction a).homEquiv M (tilde V)).symm_apply_apply _
  exact IsIso.of_isIso_fac_right h

end IsoComm.V19.Hilb.Affine.Descent
