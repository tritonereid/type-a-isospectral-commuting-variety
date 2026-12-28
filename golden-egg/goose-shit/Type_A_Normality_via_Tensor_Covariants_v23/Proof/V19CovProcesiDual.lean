import Proof.V19CovProcesiAction

/-!
# Localization and dualization of Procesi actions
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



open Hilb.External Hilb.Smooth Cx Coloring
variable {n m : ℕ}


variable (S : Finset (Fin (count n m))) (hS : S.Nonempty)

abbrev endSection (φ : P n m ⟶ P n m) :
    Module.End (A S) (Sec (baseMap S hS) (P n m)) :=
  (moduleSpecΓFunctor.map ((restrictFunctor (baseMap S hS)).map φ)).hom

def chartDual : Module.Dual (A S) (Sec (baseMap S hS) (P n m)) ≃ₗ[A S] Dual S :=
  (chart S hS).symm.dualMap

lemma chartDual_perm (σ : Orderings m)
    (d : Module.Dual (A S) (Sec (baseMap S hS) (P n m))) :
    chartDual S hS ((endSection S hS (permutation n σ⁻¹)).dualMap d) =
      dualS S σ (chartDual S hS d) := by
  ext x : 1
  change d ((permutation n σ⁻¹).app (baseOpen S hS) ((chart S hS).symm x)) =
    d ((chart S hS).symm (permMap S σ⁻¹ x))
  apply congrArg d
  apply (chart S hS).injective
  rw [chart_permutation,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

lemma chartDual_poly (p : R n m)
    (d : Module.Dual (A S) (Sec (baseMap S hS) (P n m))) :
    chartDual S hS ((endSection S hS (polynomial p)).dualMap d) =
      dualQ S p (chartDual S hS d) := by
  ext x : 1
  change d ((polynomial p).app (baseOpen S hS) ((chart S hS).symm x)) =
    d ((chart S hS).symm (multMap S p x))
  apply congrArg d
  apply (chart S hS).injective
  rw [chart_polynomial,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

end IsoComm.V19.Hilb.Procesi
