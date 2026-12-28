import Proof.V23PairDomain
import Proof.V23PairLower
import Proof.V23PairRegular
import Proof.V23PairDepth
import Proof.V23PairTangent
import Proof.V19CovSmooth

/-! # Regularity on products of determinant charts -/
noncomputable section
namespace IsoComm.V23.Pair
open V19 V19.Hilb V19.Hilb.Smooth V19.Cx Algebra
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 950000

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

abbrev Product (S T : Finset (Fin (count n m))) := A S ⊗[ℂ] A T

theorem domain (S T : Finset (Fin (count n m))) : IsDomain (Product S T) :=
  tensor_rat (CoordIndex n m) (K n m) (IsScalarTower.toAlgHom ℂ (A T) (K n m))
    Subtype.val_injective

theorem finite (hS : S.Nonempty) (hT : T.Nonempty) : FiniteType ℂ (Product S T) := by
  have := finite_type (⟨hS.choose,hS.choose_spec⟩ : ↥S)
  have := finite_type (⟨hT.choose,hT.choose_spec⟩ : ↥T)
  exact FiniteType.trans (S := A S) inferInstance inferInstance

theorem trdeg_chart (hS : S.Nonempty) : (↑(2 * (m+n)) : Cardinal) ≤ trdeg ℂ (A S) := by
  have := Procesi.finite hS
  have hi : Function.Injective (algebraMap (A S) (U S)) := fun _ _ e =>
    Subtype.ext (congrArg (fun u : U S => u.val) e)
  have : Module.IsTorsionFree (A S) (U S) := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  let f := IsScalarTower.toAlgHom ℂ (R n m) (U S)
  have hf : Function.Injective f := fun _ _ e => embed_inj n m (congrArg (fun u : U S => u.val) e)
  have h := trdeg_le_of_injective f hf
  rw [← trdeg_add_eq ℂ (A S) (A := U S), trdeg_eq_zero_iff.mpr
    (Algebra.IsIntegral.isAlgebraic (R := A S) (A := U S)),add_zero] at h
  convert h using 1
  simp [R,Coloring.TestPoly,two_mul,add_comm,add_left_comm]

theorem dimension (hS : S.Nonempty) (hT : T.Nonempty) :
    (↑(2*(m+n) + 2*(m+n)) : WithBot ℕ∞) ≤ ringKrullDim (Product S T) := by
  have := domain S T
  have := finite_type (⟨hS.choose,hS.choose_spec⟩ : ↥S)
  have := finite_type (⟨hT.choose,hT.choose_spec⟩ : ↥T)
  exact lower ℂ (A S) (A T) _ _ (trdeg_chart hS) (trdeg_chart hT)

theorem grade_of_dimension (hS : S.Nonempty) (hT : T.Nonempty)
    (I : Ideal (Product S T)) (h : ∀ (p : Ideal (Product S T)) [p.IsPrime], I ≤ p →
      ringKrullDim (Product S T ⧸ p) ≤ (↑(2*(m+n)) : WithBot ℕ∞)) :
    (↑(2*(m+n)) : ℕ∞) ≤ I.depth (ModuleCat.of (Product S T) (Product S T)) := by
  have := domain S T
  have := finite hS hT
  have := FiniteType.isNoetherianRing ℂ (Product S T)
  generalize he : 2*(m+n) = d
  cases d with
  | zero => simp
  | succ r =>
    apply grade
    intro p hp hI
    apply sequence ℂ _ p _ r (dimension hS hT)
    · refine lt_of_le_of_lt (add_le_add_left (h p hI) _) ?_
      rw [← Nat.cast_add, Nat.cast_lt, he]
      omega
    · intro L _ _ _
      exact tangent ℂ (A S) (A T) L _ _
        (fun [_] => chart_bound (⟨hS.choose,hS.choose_spec⟩ : ↥S) L)
        (fun [_] => chart_bound (⟨hT.choose,hT.choose_spec⟩ : ↥T) L)

end IsoComm.V23.Pair
