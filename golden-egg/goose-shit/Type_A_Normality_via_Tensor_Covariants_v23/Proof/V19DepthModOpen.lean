import Proof.V19DepthModExtend

/-! # Restrictions along affine opens are canonical scalar extensions -/

noncomputable section
namespace IsoComm.V19.Hilb.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {R S T : CommRingCat.{0}} {X Y : Scheme.{0}}

open TensorProduct

abbrev Sec (a : Spec R ⟶ X) [IsOpenImmersion a] (M : X.Modules) : ModuleCat R :=
  sect (M.restrict a)

variable (M : X.Modules) {a : Spec R ⟶ X} {b : Spec S ⟶ X}
  [IsOpenImmersion a] [IsOpenImmersion b] {f : R ⟶ S}
  [IsOpenImmersion (Spec.map f)] (h : Spec.map f ≫ a = b)

def compareOpen :
    (M.restrict a).restrict (Spec.map f) ≅ M.restrict b :=
  (restrictFunctorComp (Spec.map f) a).symm.app M ≪≫
    (restrictFunctorCongr h).app M

def openStep : Sec a M →ₛₗ[f.hom] Sec b M :=
  (moduleSpecΓFunctor.map (compareOpen M h).hom).hom.comp
    (unitMap (restrictAdjunction (Spec.map f)) (M.restrict a))

include h in
lemma range_mono : b ''ᵁ ⊤ ≤ a ''ᵁ ⊤ := by
  subst b
  rw [Scheme.Hom.comp_image]
  exact Scheme.Hom.image_mono _ le_top

def along {U V : X.Opens} (g : V ≤ U) := M.presheaf.map (homOfLE g).op

theorem openStep_apply (x : Sec a M) :
    openStep M h x = along M (range_mono h) x := by
  change (((restrictAdjunction (Spec.map f)).unit.app (M.restrict a)).app ⊤ ≫
    ((restrictFunctorComp (Spec.map f) a).inv.app M).app ⊤ ≫
    ((restrictFunctorCongr h).hom.app M).app ⊤) x = _

  rw [restrictAdjunction_unit_app_app,restrictFunctorComp_inv_app_app,
    restrictFunctorCongr_hom_app_app,restrict_map,← M.presheaf.map_comp,
    ← M.presheaf.map_comp]
  rfl

section
variable [Algebra R S] [IsOpenImmersion (affineMap R S)]
    (e : affineMap R S ≫ a = b) [M.IsQuasicoherent]

def openTensor : (S ⊗[R] Sec a M) ≃ₗ[S] Sec b M :=
  (tensorEquiv (restrictAdjunction (affineMap R S)) (M.restrict a)).trans
    (moduleSpecΓFunctor.mapIso (compareOpen M e)).toLinearEquiv

theorem openTensor_one (x : Sec a M) :
    openTensor M e (1 ⊗ₜ[R] x) = openStep M e x := by
  rw [openTensor,LinearEquiv.trans_apply,tensorEquiv_one]
  rfl

end

end IsoComm.V19.Hilb.Affine
