import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! # Identifying two quotients via common representatives -/

noncomputable section
namespace IsoComm.V23.Page
open CategoryTheory

variable {R X Y Z : Type} [CommRing R] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module R X] [Module R Y] [Module R Z]

variable (f : X →ₗ[R] Y) (g : X →ₗ[R] Z)
  (hf : Function.Surjective f) (hg : Function.Surjective g)

/-- Descend along a surjection. -/
def descend (h : ∀ x, f x = 0 → g x = 0) : Y →ₗ[R] Z :=
  (f.ker.liftQ g (fun x hx => h x hx)).comp (f.quotKerEquivOfSurjective hf).symm.toLinearMap

lemma descend_apply (h : ∀ x, f x = 0 → g x = 0) (x : X) :
    descend f g hf h (f x) = g x := by
  have he : (f.quotKerEquivOfSurjective hf).symm (f x) = Submodule.Quotient.mk x := by
    apply (f.quotKerEquivOfSurjective hf).injective
    rw [LinearEquiv.apply_symm_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]
  simp only [descend, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he]
  rfl

def quotientEquiv (h : ∀ x, f x = 0 ↔ g x = 0) : Y ≃ₗ[R] Z where
  __ := descend f g hf fun x => (h x).mp
  invFun := descend g f hg fun x => (h x).mpr
  left_inv y := by
    obtain ⟨x,rfl⟩ := hf y
    change descend _ _ _ _ (descend _ _ _ _ (f x)) = _
    rw [descend_apply, descend_apply]
  right_inv z := by
    obtain ⟨x,rfl⟩ := hg z
    change descend _ _ _ _ (descend _ _ _ _ (g x)) = _
    rw [descend_apply, descend_apply]

lemma quotientEquiv_apply (h : ∀ x, f x = 0 ↔ g x = 0) (x : X) :
    quotientEquiv f g hf hg h (f x) = g x :=
  descend_apply f g hf _ _

end IsoComm.V23.Page
