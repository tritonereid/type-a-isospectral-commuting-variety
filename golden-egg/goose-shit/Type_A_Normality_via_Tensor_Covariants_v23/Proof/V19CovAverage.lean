import Proof.V19CovSlot

/-!
# Inverse on products of single-plane polynomials

The formula evaluates the symmetric map on a pure symmetric tensor and
recovers the tensor product of hⱼ(x,y)v. It holds in the normalization,
before restriction to a diagonal pair.
-/
noncomputable section
namespace IsoComm.V19.Evaluation
open Matrix Cov Diag Equiv MvPolynomial Chart.Row Coloring FFT
variable {n m : ℕ}
attribute [local instance] IsoComm.V19.FFT.normAlg IsoComm.V19.FFT.normMod

section General
variable {N : Type} [CommRing N] [Algebra ℂ N] {ρ : Action n ℂ N}

def pureMap (ρ : Action n ℂ N) (v : Fin n → N) (r : Word n m) : space ρ m →ₗ[ℂ] N where
  toFun T := onPure T.val v r
  map_add' T U := by
    change ((T.val+U.val).mulVec _) r = _
    rw [Matrix.add_mulVec]; rfl
  map_smul' c T := by
    change ((c • T.val).mulVec _) r = _
    rw [Matrix.smul_mulVec]; rfl

def averaged (T : space ρ m) : space ρ m :=
  (Fintype.card (Perm (Fin m)) : ℂ)⁻¹ • ∑ σ : Perm (Fin m), permIn σ T

lemma onPure_average (T : space ρ m) (v : Fin n → N) :
    onPure (averaged T).val v = onPure T.val v := by
  funext r
  change pureMap ρ v r (averaged T) = pureMap ρ v r T
  have he (σ : Perm (Fin m)) : pureMap ρ v r (permIn σ T) = pureMap ρ v r T :=
    congrFun (onPure_perm σ T v) r
  rw [averaged,map_smul,map_sum]
  simp only [he,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr
    Fintype.card_ne_zero),one_smul]

end General

lemma diag_average_operator (n : ℕ) (H : Fin m → Plane) :
    V19.diag n m (averaged (operator n H)) = avg (slots n H) := by
  rw [averaged,map_smul,map_sum,avg]
  simp only [diag_permIn,operator_graph,permAct_graph,one_mul]
  have he : ∑ σ : Perm (Fin m), graph σ⁻¹ (slots n H) =
      ∑ σ : Perm (Fin m), graph σ (slots n H) :=
    Equiv.sum_comp (Equiv.inv _) (fun σ => graph σ (slots n H))
  rw [he]
  funext r s
  simp only [Pi.smul_apply,smul_eq_C_mul,smul_eq_mul]

def symOperator (n : ℕ) (H : Fin m → Plane) : SymSource n m :=
  ⟨averaged (operator n H),(symmetric_iff _).mpr (by rw [diag_average_operator]; exact avg_mem _)⟩

lemma symOperator_eq (hg : generated n m) (H : Fin m → Plane) :
    hg.symmetricCoordinate (symOperator n H) = Ideal.Quotient.mk _ (slots n H) := by
  apply (Polygraph.coordinateLin n m).injective
  apply Subtype.ext
  funext r
  rw [hg.coordinate_apply,Polygraph.coordinateLin_mk,← rows_def]
  change rows n m (V19.diag n m (averaged (operator n H))) r = _
  rw [diag_average_operator,rows_avg]

theorem inverse_formula (hg : generated n m) (H : Fin m → Plane) (v : Fin n → Norm n)
    (r : Word n m) :
    onPure (hg.symmetricCoordinate.symm (Ideal.Quotient.mk _ (slots n H))).val.val v r =
      ∏ i, (xy n (H i)).mulVec v (r i) := by
  rw [← symOperator_eq hg,LinearEquiv.symm_apply_apply]
  exact (congrFun (onPure_average (operator n H) v) r).trans (operator_pure H v r)

end IsoComm.V19.Evaluation
