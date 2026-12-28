import Proof.V19DepthModQC

/-! # Cartesian transition maps on an affine atlas -/

noncomputable section
namespace IsoComm.V19.Hilb.Affine.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {R S T : CommRingCat.{0}} {X Y : Scheme.{0}}

open TensorProduct Glued

open scoped ChangeOfRings
variable {f : R ⟶ S} {V : ModuleCat R} {W : ModuleCat S}

/-- A semilinear transition exhibits its target as extension of scalars. -/
def Extends (f : R ⟶ S) (u : V →ₛₗ[f.hom] W) : Prop :=
  ∃ e : (ModuleCat.extendScalars f.hom).obj V ≅ W,
    ∀ x : V, e.hom ((1 : S) ⊗ₜ[R,f.hom] x) = u x

lemma extends_iff (u : V →ₛₗ[f.hom] W) :
    Extends f u ↔
      letI := f.hom.toAlgebra
      ∃ e : (S ⊗[R] V) ≃ₗ[S] W, ∀ x : V, e (1 ⊗ₜ[R] x) = u x := by
  let := f.hom.toAlgebra
  constructor
  · rintro ⟨e,he⟩
    exact ⟨e.toLinearEquiv,he⟩
  · rintro ⟨e,he⟩
    exact ⟨e.toModuleIso,he⟩

variable {u : V →ₛₗ[f.hom] W} (hu : Extends f u) [IsOpenImmersion (Spec.map f)]

def induce : (ModuleCat.extendScalars f.hom).obj (sect (tilde V)) ≅ W :=
  (ModuleCat.extendScalars f.hom).mapIso (tilde.isoTop V).symm ≪≫ hu.choose

omit [IsOpenImmersion (Spec.map f)] in
lemma induce_one (x : V) :
    (induce hu).hom ((1 : S) ⊗ₜ[R,f.hom] (tilde.isoTop V).hom x) = u x := by
  rw [induce,Iso.trans_hom,ModuleCat.comp_apply,CategoryTheory.Functor.mapIso_hom,
    ModuleCat.ExtendScalars.map_tmul,Iso.symm_hom]
  erw [← ModuleCat.comp_apply,Iso.hom_inv_id]
  exact hu.choose_spec x

def localIso :
    (tilde V).restrict (Spec.map f) ≅ tilde W :=
  (toPull (restrictAdjunction (Spec.map f)) (tilde V)).symm ≪≫
    (tilde.functor S).mapIso (induce hu)

def localHom : tilde V ⟶ (pushforward (Spec.map f)).obj (tilde W) :=
  (restrictAdjunction (Spec.map f)).homEquiv _ _ (localIso hu).hom

lemma local_comp :
    (sectionIso (restrictAdjunction (Spec.map f)) (tilde V)).hom ≫
      moduleSpecΓFunctor.map (localIso hu).hom =
    (induce hu).hom ≫ (tilde.isoTop W).hom := by
  rw [sectionIso,Iso.trans_hom,CategoryTheory.Functor.mapIso_hom,Category.assoc,
    ← CategoryTheory.Functor.map_comp,localIso,Iso.trans_hom,
    Iso.symm_hom,Iso.hom_inv_id_assoc]
  exact (tilde.toTildeΓNatIso.hom.naturality (induce hu).hom).symm

end IsoComm.V19.Hilb.Affine.Descent
