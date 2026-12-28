import Proof.V24DepthInputCohen
import Proof.V24DepthInputCharts
import Proof.V19DepthDimChart
import Mathlib.RingTheory.Localization.AsSubring

/-!
# Dimension and Cohen–Macaulayness on the Hilbert atlas

The function field computes the dimension of each ordered chart.
The finite integral map to the Hilbert chart preserves dimension.
The tangent calculation there supplies the regular sequences of full
height, which ascend to both finite flat families in Lemma 4.8.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
open V19 V19.Hilb V19.Cx V19.Hilb.Smooth V19.Hilb.Frame
variable {n m : ℕ} {S : Finset (Fin (count n m))}

theorem ordered_dimension (S : Finset (Fin (count n m))) :
    ringKrullDim (U S) = (↑(2*(m+n)) : WithBot ℕ∞) := by
  have := Fiber.chart_finite S
  have : Algebra.FiniteType ℂ (U S) :=
    .trans (inferInstance : Algebra.FiniteType ℂ (R n m)) inferInstance
  obtain ⟨a,ha,hk⟩ := Dimension.affine_fraction ℂ (U S) (K n m)
  obtain ⟨b,hb,hl⟩ := Dimension.affine_fraction ℂ (R n m) (K n m)
  have he : a = b := Nat.cast_injective (hk.symm.trans hl)
  rw [ha, he, ← hb, Dimension.dim_planes]

theorem base_dimension (hS : S.Nonempty) :
    ringKrullDim (A S) = (↑(2*(m+n)) : WithBot ℕ∞) := by
  have := Procesi.finite hS
  have : FaithfulSMul (A S) (U S) := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    exact fun x y h => Subtype.ext (congrArg (fun z : U S => z.val) h)
  rw [← Dimension.dimension_integral (A S) (U S), ordered_dimension]

theorem base_cm (hS : S.Nonempty) : CohenMacaulay (A S) := by
  let a : ↥S := ⟨_,hS.choose_spec⟩
  have := noetherian_base hS
  have := Smooth.finite_type a
  intro p _
  apply cm_of_sequences
  intro r hr
  have ht : ringKrullDim (A S ⧸ p) + r < (↑(2*(m+n)) : WithBot ℕ∞) := by
    apply Dimension.strict_of_succ
    have hd := Dimension.height_dim p
    rw [base_dimension hS, ← hr, WithBot.coe_natCast, Nat.cast_succ, ← add_assoc] at hd
    exact hd
  exact Smooth.local_depth ℂ (K n m) (B:=A S) Subtype.val_injective p
    (2*(m+n)) r ht (chart_bound a p.ResidueField) ⟨(chart_bound a _).1,generic_rank a⟩

theorem ordered_cm (hS : S.Nonempty) : CohenMacaulay (U S) := by
  have := noetherian_base hS
  have := noetherian_ordered S
  have := Procesi.finite hS
  have := Procesi.flat hS
  exact (base_cm hS).finite_flat

theorem family_cm (a : ↥S) : CohenMacaulay (Plane (A S) ⧸ family a) := by
  have hS : S.Nonempty := ⟨_,a.property⟩
  have := noetherian_base hS
  obtain ⟨_,_⟩ := family_free a
  exact (base_cm hS).finite_flat

theorem universal_family_cm (m : ℕ) (D : Finset (Fin (count 0 m))) (a : ↥D)
    (Q : Ideal (Plane (A D) ⧸ family a)) [Q.IsPrime] :
    (depthAt Q : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime Q) :=
  (family_cm a).dimension Q

end IsoComm.V23.DepthInput
