import Proof.V19CovProcesiMap

/-!
# Multiplication by a section of the direct image algebra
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


variable {X Y : Scheme.{0}} (i : X ⟶ Y) (z : Γ(X, ⊤))

abbrev cut (V : X.Opens) : Γ(X, V) :=
  X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op z

lemma cut_res {U V : X.Opens} (h : V ≤ U) :
    X.presheaf.map (homOfLE h).op (cut z U) = cut z V := by
  rw [cut,← CommRingCat.comp_apply,← X.presheaf.map_comp]
  rfl

def byFunction (z : Γ(X, ⊤)) : direct i ⟶ direct i where
  val.app U := ModuleCat.ofHom (X := Γ(direct i, U.unop)) (Y := Γ(direct i, U.unop)) (R:=Γ(Y, U.unop))
   ({ toFun := fun x => cut z (i ⁻¹ᵁ U.unop) * (show Γ(X, i ⁻¹ᵁ U.unop) from x)
      map_add' := fun _ _ => mul_add (cut z (i ⁻¹ᵁ U.unop)) _ _
      map_smul' := fun r x => mul_left_comm (cut z (i ⁻¹ᵁ U.unop)) (i.app U.unop r) x } :
      Γ(direct i, U.unop) →ₗ[Γ(Y, U.unop)] Γ(direct i, U.unop))
  val.naturality := by
    intro U V φ
    ext x
    have h : i ⁻¹ᵁ V.unop ≤ i ⁻¹ᵁ U.unop := ((TopologicalSpace.Opens.map i.base).map φ.unop).le
    change cut z (i ⁻¹ᵁ V.unop) * X.presheaf.map (homOfLE h).op x =
      X.presheaf.map (homOfLE h).op (cut z (i ⁻¹ᵁ U.unop) * (show Γ(X, i ⁻¹ᵁ U.unop) from x))
    rw [map_mul, cut_res z h]

lemma byFunction_app (U : Y.Opens) (x : Γ(direct i, U)) :
    (byFunction i z).app U x = cut z (i ⁻¹ᵁ U) * (show Γ(X, i ⁻¹ᵁ U) from x) := rfl

end IsoComm.V19.Hilb.Procesi
