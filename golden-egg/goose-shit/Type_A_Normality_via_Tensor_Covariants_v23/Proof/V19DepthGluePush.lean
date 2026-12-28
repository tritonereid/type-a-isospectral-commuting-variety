import Proof.V19DepthGlueLocal

/-! # Pushing the chart transitions to the ambient scheme -/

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

abbrev direct (a : Spec R ⟶ X) (V : ModuleCat R) : X.Modules :=
  (pushforward a).obj (tilde V)

variable {a : Spec R ⟶ X} {b : Spec S ⟶ X} {f : R ⟶ S}
    {V : ModuleCat R} {W : ModuleCat S} {u : V →ₛₗ[f.hom] W}
    (e : Spec.map f ≫ a = b) (hu : Extends f u)

def pushId (W : ModuleCat S) :
    (pushforward a).obj ((pushforward (Spec.map f)).obj (tilde W)) ≅ direct b W :=
  (pushforwardComp (Spec.map f) a).app _ ≪≫ (pushforwardCongr e).app _

lemma pushId_top :
    (pushId e W).hom.app ⊤ = 𝟙 Γ(tilde W, ⊤) := by
  rw [pushId,Iso.trans_hom,Hom.comp_app,Iso.app_hom,Iso.app_hom,
    pushforwardComp_hom_app_app,pushforwardCongr_hom_app_app]
  change 𝟙 _ ≫ (tilde W).presheaf.map (𝟙 _) = _
  rw [(tilde W).presheaf.map_id,Category.id_comp]
  rfl

include e in
lemma direct_ext [IsOpenImmersion a] {φ ψ : direct a V ⟶ direct b W}
    (h : ∀ x, φ.app ⊤ (gen V x) = ψ.app ⊤ (gen V x)) : φ = ψ := by
  apply (cancel_mono (pushId e W).inv).mp
  let F := pushforward a
  let N := (pushforward (Spec.map f)).obj (tilde W)
  let p : tilde V ⟶ N := F.preimage (φ ≫ (pushId e W).inv)
  let q : tilde V ⟶ N := F.preimage (ψ ≫ (pushId e W).inv)
  have hp : F.map p = φ ≫ (pushId e W).inv := F.map_preimage _
  have hq : F.map q = ψ ≫ (pushId e W).inv := F.map_preimage _
  rw [← hp,← hq]
  apply congrArg F.map
  apply tilde_ext
  intro x
  change (F.map p).app ⊤ (gen V x) = (F.map q).app ⊤ (gen V x)
  rw [hp,hq,Hom.comp_app,Hom.comp_app,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,h]

variable [IsOpenImmersion (Spec.map f)]

def lifted : direct a V ⟶ direct b W :=
  (pushforward a).map (localHom hu) ≫ (pushId e W).hom

lemma lifted_gen (x : V) : (lifted e hu).app ⊤ (gen V x) = gen W (u x) := by
  rw [lifted,Hom.comp_app,pushId_top]
  exact local_gen hu x

end IsoComm.V19.Hilb.Affine.Descent
