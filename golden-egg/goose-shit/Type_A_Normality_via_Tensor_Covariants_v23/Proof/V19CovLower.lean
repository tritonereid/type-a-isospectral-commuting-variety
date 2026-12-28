import Proof.V19CovLowerChart
import Proof.V19CovFiber

/-!
# Equality in the dimension formula for geometric Hilbert fibers

The chartwise supremum computes the dimension of the finite affine
cover. Both estimates hold over every field extension of the ground
field. Passing to the reduced fiber preserves the dimension.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open scoped Classical TensorProduct
variable {n m : ℕ}

namespace Lower
variable (k : Type) [Field k] [Algebra ℂ k] [Algebra (R n m) k]
    [IsScalarTower ℂ (R n m) k]

def config (n m : ℕ) (k : Type) [Field k] [Algebra (R n m) k] : Stratum n m (k × k) :=
  let f := algebraMap (R n m) k
  ⟨fun i => (f (zx m i),f (zy m i)),fun j => (f (px n j),f (py n j))⟩

lemma upper (S : Finset (Fin (count n m))) :
    ringKrullDim (k ⊗[R n m] ↥(ordered n m S)) ≤ (↑(config n m k).pfiber : WithBot ℕ∞) := by
  let s := config n m k
  obtain ⟨T,hc,ht⟩ := Fiber.choose_points s
  have hs : ∀ i ∈ T, ∀ j ∈ T, j ≠ i →
      algebraMap (R n m) k (px n i) ≠ algebraMap (R n m) k (px n j) ∨
      algebraMap (R n m) k (py n i) ≠ algebraMap (R n m) k (py n j) := by
    intro i hi j hj hji
    by_contra! h
    exact hji (ht hi hj (Prod.ext h.1 h.2)).symm
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℂ k).injective
  apply Fiber.dim_cancel T.card
  refine (add_le_add_left (Fiber.balanced_dim k S T) _).trans
    ((Fiber.cuts_dim k S T hs).trans ?_)
  change (m : WithBot ℕ∞) ≤ (s.pfiber : WithBot ℕ∞) + T.card
  rw [hc,← Nat.cast_add,Stratum.pfiber,Nat.sub_add_cancel s.ps_card]

lemma lower (n m : ℕ) (k : Type) [Field k] [Algebra ℂ k] [Algebra (R n m) k]
    [IsScalarTower ℂ (R n m) k] :
    ∃ i : Fin (count n m), (↑(config n m k).pfiber : WithBot ℕ∞) ≤
      ringKrullDim (k ⊗[R n m] ↥(ordered n m {i})) := by
  let f := algebraMap (R n m) k
  let x (i : Fin m) := f (px n i)
  let y (i : Fin m) := f (py n i)
  obtain ⟨t,ht⟩ := separator x y
  let v : k × k → k := fun p => p.1 + algebraMap ℂ k t * p.2
  let s := config n m k
  have hv (i : Fin m) : f (Curve.primary n t i) = v (s.p i) := by
    rw [Curve.primary,map_add,map_mul]
    have h : f (MvPolynomial.C t) = algebraMap ℂ k t :=
      (IsScalarTower.algebraMap_apply ℂ (R n m) k t).symm
    rw [h]
    rfl
  have hi : Set.InjOn v (s.ps : Set _) := by
    intro a ha b hb h
    obtain ⟨i,rfl⟩ := (s.mem_ps a).mp ha
    obtain ⟨j,rfl⟩ := (s.mem_ps b).mp hb
    change x i + algebraMap ℂ k t * y i = x j + algebraMap ℂ k t * y j at h
    have hy := ht i j h
    rw [hy] at h
    exact Prod.ext (add_right_cancel h) hy
  have he : (Finset.univ.image fun i : Fin m => f (Curve.primary n t i)).card = s.ps.card := by
    simp only [hv]
    change (Finset.univ.image (v ∘ s.p)).card = s.ps.card
    rw [← Finset.image_image]
    exact Finset.card_image_of_injOn hi
  obtain ⟨g,hg⟩ := slope_family (n:=n) (m:=m) (d:=s.pfiber) (k:=k) t
    (fun i j e => ht i j ((hv i).symm.trans (e.trans (hv j))))
    (by change (Finset.univ.image fun i : Fin m => f (Curve.primary n t i)).card + s.pfiber = m
        rw [he,Stratum.pfiber]
        have := s.ps_card
        omega)
  exact chart_lower (D:=Curve.slopeDet n m t) (f:=g) hg (Curve.slope_mem _ _ _)
    (Curve.slope_ne _ _ _)

lemma reduced_dim (A : Type) [CommRing A] :
    ringKrullDim (A ⧸ nilradical A) = ringKrullDim A := by
  rw [ringKrullDim_quotient,PrimeSpectrum.zeroLocus_nilradical]
  exact Order.krullDim_eq_of_orderIso OrderIso.Set.univ

end Lower

/-- The dimension on an arbitrary geometric fiber, measured on the affine cover. -/
theorem geometric_dim (n m : ℕ) (k : Type) [Field k] [Algebra ℂ k] [Algebra (R n m) k]
    [IsScalarTower ℂ (R n m) k] :
    (⨆ i : Fin (count n m), ringKrullDim
      ((k ⊗[R n m] ↥(ordered n m {i})) ⧸ nilradical (k ⊗[R n m] ↥(ordered n m {i})))) =
        (↑(Lower.config n m k).pfiber : WithBot ℕ∞) := by
  simp only [Lower.reduced_dim]
  obtain ⟨i,hi⟩ := Lower.lower n m k
  exact le_antisymm (iSup_le fun j => Lower.upper k {j}) (le_iSup_of_le i hi)

end IsoComm.V19.Hilb
