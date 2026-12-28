import Proof.V19CovQuotSections

/-!
# The affine module of the direct image of the structure sheaf
-/

noncomputable section
namespace IsoComm.V19.Hilb.Procesi
open AlgebraicGeometry CategoryTheory
open Hilb.Affine Scheme.Modules
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} {R S : CommRingCat.{0}}

abbrev direct (i : X ⟶ Y) : Y.Modules :=
  (pushforward i).obj (.unit X.ringCatSheaf)

lemma sections_inv (g : Spec R ⟶ Y) [IsOpenImmersion g] :
    (sections g (g ''ᵁ ⊤) rfl).inv = (Scheme.ΓSpecIso R).inv ≫ (g.appIso ⊤).inv := by
  simp [sections]

variable (f : Spec S ⟶ X) [IsOpenImmersion f] (g : Spec R ⟶ Y) [IsOpenImmersion g]
    (i : X ⟶ Y) (h : i ⁻¹ᵁ (g ''ᵁ ⊤) = f ''ᵁ ⊤)

lemma pull_square (F : R ⟶ S) (c : f ≫ i = Spec.map F ≫ g) :
    (Scheme.ΓSpecIso R).inv ≫ (g.appIso ⊤).inv ≫ i.app (g ''ᵁ ⊤) ≫ (sections f _ h).hom = F := by
  rw [← Category.assoc,← sections_inv,Scheme.Hom.app_eq_appLE,
    sections_natural h rfl i F c,Iso.inv_hom_id_assoc]

lemma mul_direct (r : R) (x : Sec g (direct i)) :
    (show Γ(X, i ⁻¹ᵁ (g ''ᵁ ⊤)) from (r • x : Sec g (direct i))) =
      i.app (g ''ᵁ ⊤) ((g.appIso ⊤).inv ((Scheme.ΓSpecIso R).inv r)) *
        (show Γ(X, i ⁻¹ᵁ (g ''ᵁ ⊤)) from x) := by
  change (show Γ(X, i ⁻¹ᵁ (g ''ᵁ ⊤)) from
    (r • (show Γ((direct i).restrict g, ⊤) from x))) = _
  rw [spec_smul]
  rfl

variable [Algebra R S]

def affineEquiv (c : f ≫ i = Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ g) :
    Sec g (direct i) ≃ₗ[R] S where
  toFun x := (sections f _ h).hom x
  invFun x := (sections f _ h).inv x
  left_inv x := (sections f _ h).commRingCatIsoToRingEquiv.left_inv x
  right_inv x := (sections f _ h).commRingCatIsoToRingEquiv.right_inv x
  map_add' x y := map_add (sections f _ h).hom.hom _ _
  map_smul' r x := by
    refine (congrArg (sections f _ h).hom.hom (mul_direct g i r x)).trans ?_
    rw [map_mul,Algebra.smul_def]
    have e := congrArg (fun u : R ⟶ S => u r) (pull_square f g i h _ c)
    exact congrArg (· * (sections f _ h).hom x) e

end IsoComm.V19.Hilb.Procesi
