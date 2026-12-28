import Proof.V19DepthModUnit

/-! # Scalar extension as a tensor product and the image of sections -/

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
open scoped ChangeOfRings

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]


private theorem explicit_exists (V : ModuleCat A) :
    ∃ e : (B ⊗[A] V) ≃ₗ[B] (ModuleCat.extendScalars (algebraMap A B)).obj V,
      ∀ (b : B) (x : V), e (b ⊗ₜ[A] x) = b ⊗ₜ[A,algebraMap A B] x := by
  have h := toAlgebra_algebraMap (R:=A) (S:=B)
  generalize algebraMap A B = g at h ⊢
  cases h
  exact ⟨LinearEquiv.refl B _,fun _ _ => rfl⟩

def explicitIso (V : ModuleCat A) :
    (B ⊗[A] V) ≃ₗ[B] (ModuleCat.extendScalars (algebraMap A B)).obj V :=
  (explicit_exists V).choose

lemma explicitIso_tmul (V : ModuleCat A) (b : B) (x : V) :
    explicitIso V (b ⊗ₜ[A] x) = b ⊗ₜ[A,algebraMap A B] x :=
  (explicit_exists V).choose_spec b x

end

variable [Algebra R S] {F : (Spec R).Modules ⥤ (Spec S).Modules}

abbrev affineMap (R S : CommRingCat.{0}) [Algebra R S] : Spec S ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

variable (adj : F ⊣ pushforward (affineMap R S))
    (M : (Spec R).Modules) [M.IsQuasicoherent]

def tensorEquiv :
    (S ⊗[R] sect M) ≃ₗ[S] sect (F.obj M) :=
  (explicitIso (sect M)).trans (sectionIso adj M).toLinearEquiv

theorem tensorEquiv_one (x : sect M) :
    tensorEquiv adj M (1 ⊗ₜ[R] x) = unitMap adj M x := by
  rw [tensorEquiv,LinearEquiv.trans_apply,explicitIso_tmul]
  exact section_one adj M x

end IsoComm.V19.Hilb.Affine
