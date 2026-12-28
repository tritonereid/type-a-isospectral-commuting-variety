import Proof.V23PushforwardSections
import Proof.V19DepthModOpen

/-! # The coefficient ring of sections on an affine chart over the target -/
noncomputable section
namespace IsoComm.V19.Cech.Direct
open AlgebraicGeometry CategoryTheory Hilb.Affine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable {X : Scheme.{0}} {R S : CommRingCat.{0}} {p : X ⟶ Spec R}
  {q : Spec S ⟶ X} [IsOpenImmersion q] {F : R ⟶ S} (hp : q ≫ p = Spec.map F)
  (M : X.Modules)

include hp in
lemma chart_scalar (r : R) :
    (q.appIso ⊤).inv ((Scheme.ΓSpecIso S).inv (F r)) =
      ringRes (show q ''ᵁ ⊤ ≤ ⊤ from le_top) (coeff p ⊤ r) := by
  rw [coeff_top]
  have e : F ≫ (Scheme.ΓSpecIso S).inv ≫ (q.appIso ⊤).inv =
      (Scheme.ΓSpecIso R).inv ≫ p.appTop ≫ X.presheaf.map (q ''ᵁ ⊤).leTop.op := by
    rw [← Category.assoc,Scheme.ΓSpecIso_inv_naturality,← hp,
      Scheme.Hom.comp_appTop, Category.assoc, Category.assoc]
    exact congrArg (fun g => (Scheme.ΓSpecIso R).inv ≫ p.appTop ≫ g) (q.app_appIso_inv ⊤)
  exact congr($(e).hom r)

abbrev chartSections (q : Spec S ⟶ X) [IsOpenImmersion q] (F : R ⟶ S)
    (M : X.Modules) := (ModuleCat.restrictScalars F.hom).obj (Sec q M)

def readChart {W : X.Opens} (hw : W = q ''ᵁ ⊤) (hp : q ≫ p = Spec.map F) :
    chartSections q F M ≃ₗ[R]
      space M ((ringRes (show W ≤ ⊤ from le_top)).comp (coeff p ⊤)) where
  toFun x := raw M hw.le x
  invFun x := raw M hw.ge x
  left_inv x := (raw_raw M hw.le hw.ge x).trans (raw_self M _)
  right_inv x := (raw_raw M hw.ge hw.le x).trans (raw_self M _)
  map_add' _ _ := map_add (raw M hw.le).hom _ _
  map_smul' r x := by
    change raw M hw.le (F r • (show Γ(M.restrict q, ⊤) from x)) =
      ringRes (show W ≤ ⊤ from le_top) (coeff p ⊤ r) • raw M hw.le x
    rw [spec_smul]
    change raw M hw.le ((q.appIso ⊤).inv ((Scheme.ΓSpecIso S).inv (F r)) •
      (show Γ(M, q ''ᵁ ⊤) from x)) = _
    rw [chart_scalar hp]
    exact (M.map_smul _ _ _).trans (congrArg (· • raw M hw.le x)
      (ringRes_ringRes _ _ _))

end IsoComm.V19.Cech.Direct
