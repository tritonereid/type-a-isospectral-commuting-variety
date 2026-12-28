import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-! # Affine pullback and extension of scalars -/

noncomputable section
namespace IsoComm.V19.Hilb.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {R S T : CommRingCat.{0}} {X Y : Scheme.{0}}

abbrev sect (M : (Spec R).Modules) : ModuleCat.{0} R := moduleSpecΓFunctor.obj M

lemma spec_smul (M : (Spec R).Modules) (r : R) (x : Γ(M, ⊤)) :
    r • x = (Scheme.ΓSpecIso R).inv r • x := by
  rw [smul_Spec_def]
  change ((Spec R).presheaf.map (𝟙 _)) _ • x = _
  rw [(Spec R).presheaf.map_id]
  rfl

lemma push_scalar (f : R ⟶ S) (M : (Spec S).Modules) (r : R)
    (x : sect ((pushforward (Spec.map f)).obj M)) :
    (show sect M from r • x) = f r • (show sect M from x) := by
  let N := (pushforward (Spec.map f)).obj M
  change (show Γ(M, ⊤) from (r • (show Γ(N, ⊤) from x))) =
    f r • (show Γ(M, ⊤) from x)
  rw [spec_smul,spec_smul]
  change (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv r) • (show Γ(M, ⊤) from x) = _
  rw [← ConcreteCategory.comp_apply,← Scheme.ΓSpecIso_inv_naturality]
  rfl

def pushEquiv (f : R ⟶ S) (M : (Spec S).Modules) :
    sect ((pushforward (Spec.map f)).obj M) ≃ₗ[R]
      (ModuleCat.restrictScalars f.hom).obj (sect M) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' := push_scalar f M

def pushIso (f : R ⟶ S) :
    pushforward (Spec.map f) ⋙ moduleSpecΓFunctor ≅
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars f.hom :=
  NatIso.ofComponents (fun M => (pushEquiv f M).toModuleIso) (fun _ => rfl)

variable {F : (Spec R).Modules ⥤ (Spec S).Modules}
    {f : R ⟶ S} (adj : F ⊣ pushforward (Spec.map f))

def extendedAdj :
    ModuleCat.extendScalars f.hom ⋙ tilde.functor S ⊣
      pushforward (Spec.map f) ⋙ moduleSpecΓFunctor :=
  ((ModuleCat.extendRestrictScalarsAdj f.hom).comp tilde.adjunction).ofNatIsoRight
    (pushIso f).symm

def affineIso :
    ModuleCat.extendScalars f.hom ⋙ tilde.functor S ≅ tilde.functor R ⋙ F :=
  (extendedAdj (f:=f)).leftAdjointUniq (tilde.adjunction.comp adj)

end IsoComm.V19.Hilb.Affine
