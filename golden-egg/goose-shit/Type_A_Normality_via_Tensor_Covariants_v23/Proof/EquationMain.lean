import Proof.Equations
import Proof.Main

/-!
# Theorem 1.1 on radical quotients by explicit equations

The coordinate rings appearing in the last statement are ambient polynomial
rings modulo the radicals of the equations for the commutator and the
ordered characteristic pencil, with trace equations in the traceless case.
-/

noncomputable section
open MvPolynomial
namespace IsoComm
namespace Points

variable {n : ℕ}

/-- Normal local rings and unique extension for an explicit reduced affine locus. -/
def locusMain (E : Set (Polys n)) : Prop :=
  NormalStalks (reducedRing E) ∧ Extension (eig1 (classes E)) (eig2 (classes E))

lemma locusMain_iff {S : Type*} (q : S → Point n) (E : Set (Polys n))
    (h : zeroLocus ℂ (Ideal.span E) = Set.range (entries ∘ q))
    [IsDomain (polynomialFunctions q)] (hinj : Function.Injective (coordA q)) :
    locusMain E ↔ NormalStalks (polynomialFunctions q) ∧ Extension (coordA q) (coordB q) := by
  let e := locusEquiv q E h
  have : IsDomain (reducedRing E) := Function.Injective.isDomain e e.injective
  have ha : eig1 (classes E) = e.symm.toRingEquiv ∘ coordA q := by
    funext i
    apply e.injective
    rw [Function.comp_apply]
    change _ = e (e.symm _)
    rw [e.apply_symm_apply]
    apply Subtype.ext
    funext p
    exact locusEquiv_classes q E h _ p
  have hb : eig2 (classes E) = e.symm.toRingEquiv ∘ coordB q := by
    funext i
    apply e.injective
    rw [Function.comp_apply]
    change _ = e (e.symm _)
    rw [e.apply_symm_apply]
    apply Subtype.ext
    funext p
    exact locusEquiv_classes q E h _ p
  rw [locusMain,normalStalks_iff,normalStalks_iff,ha,hb,extension_equiv_iff _ hinj]
  exact and_congr ⟨fun _ => IsIntegrallyClosed.of_equiv e.toRingEquiv,
    fun _ => IsIntegrallyClosed.of_equiv e.symm.toRingEquiv⟩ Iff.rfl

theorem locusMain_equations_iff (n : ℕ) :
    locusMain (equations n) ↔ NormalStalks (PointCoord n) ∧
      Extension (coordA (id : Point n → Point n)) (coordB id) := by
  have : IsDomain (polynomialFunctions (id : Point n → Point n)) :=
    Function.Injective.isDomain (pointEquiv n).symm (pointEquiv n).symm.injective
  apply locusMain_iff (id : Point n → Point n) _ (zeroLocus_equations n)
  have h : coordA (id : Point n → Point n) = (pointEquiv n).toRingEquiv ∘ eigA := by
    funext i
    apply Subtype.ext
    funext p
    exact (Density.atPoint_a p i).symm
  rw [h]
  exact (pointEquiv n).injective.comp (eigA_injective n)

theorem locusMain_slEquations_iff (hn : 0 < n) :
    locusMain (slEquations n) ↔ NormalStalks (SLPointCoord n) ∧
      Extension (coordA (Subtype.val : SLPoint n → Point n)) (coordB Subtype.val) := by
  have : IsDomain (polynomialFunctions (Subtype.val : SLPoint n → Point n)) :=
    Function.Injective.isDomain (slPointEquiv hn).symm (slPointEquiv hn).symm.injective
  apply locusMain_iff (Subtype.val : SLPoint n → Point n) _ (zeroLocus_slEquations n)
  have h : coordA (Subtype.val : SLPoint n → Point n) =
      (slPointEquiv hn).toRingEquiv ∘ eigASL := by
    funext i
    apply Subtype.ext
    funext p
    exact ((slPointEquiv_apply hn (eigA i) p).trans (Density.atPoint_a _ _)).symm
  rw [h]
  exact (slPointEquiv hn).injective.comp (eigASL_injective n)

end Points

open Points

theorem main_iff_equations {n : ℕ} (hn : 0 < n) :
    Main n ↔ locusMain (equations n) ∧ locusMain (slEquations n) := by
  rw [← geometricMain_iff hn,locusMain_equations_iff,locusMain_slEquations_iff hn,GeometricMain]
  tauto

/-- Theorem 1.1 for the radicals of the explicit ideals, in all positive ranks. -/
theorem theorem11_equations (n : ℕ) (hn : 0 < n) :
    locusMain (equations n) ∧ locusMain (slEquations n) :=
  (main_iff_equations hn).mp (theorem11 n hn)

end IsoComm
