import Proof.V19DepthGlueChange

/-! # Evaluation and local invertibility of transition morphisms -/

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
    {u : V →ₛₗ[f.hom] W} (hu : Extends f u) [IsOpenImmersion (Spec.map f)]

abbrev gen (V : ModuleCat R) (x : V) : Γ(tilde V, ⊤) := (tilde.isoTop V).hom x

lemma local_gen (x : V) : (localHom hu).app ⊤ (gen V x) = gen W (u x) := by
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (local_comp hu))
    ((1 : S) ⊗ₜ[R,f.hom] (tilde.isoTop V).hom x)
  change moduleSpecΓFunctor.map (localIso hu).hom
      ((sectionIso (restrictAdjunction (Spec.map f)) (tilde V)).hom _) =
    (tilde.isoTop W).hom ((induce hu).hom _) at h
  rw [induce_one,section_one] at h
  exact h

lemma local_iso (U : (Spec R).Opens) (hU : U ≤ (Spec.map f).opensRange) :
    IsIso ((localHom hu).app U) := by
  rw [localHom,Adjunction.homEquiv_unit,Hom.comp_app,restrictAdjunction_unit_app_app,
    pushforward_map_app]
  have he := (Spec.map f).image_preimage_eq_opensRange_inf U
  rw [inf_eq_right.mpr hU] at he
  have hi : IsIso (homOfLE ((Spec.map f).image_preimage_le U)) := by
    rw [show homOfLE ((Spec.map f).image_preimage_le U) = eqToHom he by rfl]
    infer_instance
  infer_instance

lemma tilde_ext {N : (Spec R).Modules} {φ ψ : tilde V ⟶ N}
    (h : ∀ x, φ.app ⊤ (gen V x) = ψ.app ⊤ (gen V x)) : φ = ψ := by
  apply (tilde.adjunction.homEquiv V N).injective
  exact ModuleCat.hom_ext (LinearMap.ext h)

end IsoComm.V19.Hilb.Affine.Descent
