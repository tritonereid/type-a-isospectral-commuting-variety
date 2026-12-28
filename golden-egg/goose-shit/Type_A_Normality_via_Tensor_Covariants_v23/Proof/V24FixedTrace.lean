import Proof.V23GeometricDual

/-!
# Evaluation at one on the dual Procesi charts

The unnormalized trace of an ordered function is its orbit sum in the
invariant subring. Dividing by the group order gives a compatible dual
section. The sum of the contragredient permutations is explicitly the
rank-one operator given by evaluation at one times the trace.
-/

noncomputable section
namespace IsoComm.V23.Fixed.Trace
open V19 V19.Hilb V19.Cx V19.Hilb.External V19.Hilb.Smooth
open scoped Classical
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n m : ℕ} (S : Finset (Fin (count n m)))

/-- The trace of a function on the ordered chart. -/
def tr : Dual S where
  toFun x := ⟨_, orbitSum_mem x.property⟩
  map_add' x y := Subtype.ext (Procesi.orbit_add x.val y.val)
  map_smul' b x := Subtype.ext (Procesi.orbit_fixed_mul b.property.2 x.val)

lemma include_tr (x : U S) :
    includeBase S (tr S x) = ∑ σ : Orderings m, permMap S σ⁻¹ x := by
  apply (show Function.Injective (ordered n m S).val from fun _ _ h => Subtype.ext h)
  rw [map_sum]
  exact (Equiv.sum_comp (Equiv.inv (Orderings m)) (fun σ => perm n σ x.val)).symm

lemma tr_one : tr S 1 = (Fintype.card (Orderings m) : A S) := by
  apply base_inj S
  rw [include_tr, map_natCast]
  have e (σ : Orderings m) : permMap S σ 1 = 1 := Subtype.ext (map_one (perm n σ))
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- The reciprocal of the order of the acting group. -/
def scale : A S := algebraMap ℂ (A S) (Fintype.card (Orderings m) : ℂ)⁻¹

lemma scale_card : scale S * (Fintype.card (Orderings m) : A S) = 1 := by
  have h : (Fintype.card (Orderings m) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [scale, ← map_natCast (algebraMap ℂ (A S)), ← map_mul, inv_mul_cancel₀ h, map_one]

/-- The normalized trace in the dual bundle. -/
def mean : Dual S := scale S • tr S

lemma mean_one : mean S 1 = 1 := by
  rw [mean, LinearMap.smul_apply, tr_one, smul_eq_mul, scale_card]

lemma dual_one (f : Dual S) : dualS S 1 f = f := by
  apply LinearMap.ext
  intro x
  change f (permMap S (1 : Orderings m)⁻¹ x) = f x
  rw [inv_one]
  exact congrArg f (Subtype.ext (perm_one x.val))

lemma dual_mul (σ τ : Orderings m) (f : Dual S) :
    dualS S (σ * τ) f = dualS S σ (dualS S τ f) := by
  apply LinearMap.ext
  intro x
  change f (permMap S (σ * τ)⁻¹ x) = f (permMap S τ⁻¹ (permMap S σ⁻¹ x))
  rw [mul_inv_rev]
  exact congrArg f (Subtype.ext (perm_mul τ⁻¹ σ⁻¹ x.val))

lemma dual_sum (f : Dual S) : ∑ σ : Orderings m, dualS S σ f = f 1 • tr S := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  change ∑ σ : Orderings m, f (permMap S σ⁻¹ x) = (f 1 • tr S) x
  have e : includeBase S (tr S x) = tr S x • (1 : U S) := by
    rw [Algebra.smul_def, mul_one]
    rfl
  rw [← map_sum, ← include_tr, e, map_smul, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_comm]

lemma dual_average (f : Dual S) :
    scale S • (∑ σ : Orderings m, dualS S σ f) = f 1 • mean S := by
  rw [dual_sum, mean, smul_comm]

lemma fixed_value (f : Dual S) (hf : ∀ σ, dualS S σ f = f) : f = f 1 • mean S := by
  rw [← dual_average]
  simp only [hf, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (A S),
    smul_smul, scale_card, one_smul]

variable {S} {T : Finset (Fin (count n m))}

lemma scale_res (h : S ⊆ T) : inclBase h (scale S) = scale T := rfl

lemma mean_res (hS : S.Nonempty) (h : S ⊆ T) :
    dualRes hS h (mean S) = mean T := by
  apply dual_ext (hS.mono h)
  intro p
  change dualRes hS h (mean S) (orderedRes h (onChart S p)) = _
  rw [dualRes_apply]
  rfl

end IsoComm.V23.Fixed.Trace
