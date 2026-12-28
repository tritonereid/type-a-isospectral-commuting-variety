import Proof.V23PairCharts
import Proof.V19CovCycleLift
import Proof.V19CovCycleOrbit

/-!
# Lifting the two projections of the Hilbert–Chow fiber product

Over an algebraically closed field both unordered points have orderings.
Their common cycle allows a relabelling so that the two polynomial maps
are identical, including at points with repeated labels.
-/
noncomputable section
namespace IsoComm.V23.Pair
open V19 V19.Hilb V19.Hilb.Smooth V19.Cx Algebra
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 900000

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

def left (S T : Finset (Fin (count n m))) : A S →ₐ[ℂ] Product S T :=
  Algebra.TensorProduct.includeLeft

def right (S T : Finset (Fin (count n m))) : A T →ₐ[ℂ] Product S T :=
  Algebra.TensorProduct.includeRight

def cycles (S T : Finset (Fin (count n m))) : Ideal (Product S T) :=
  Ideal.span (Set.range fun r : Symmetric.B n m =>
    left S T (Symmetric.chow S r) - right S T (Symmetric.chow T r))

def coords (S : Finset (Fin (count n m))) : R n m →ₐ[ℂ] U S :=
  IsScalarTower.toAlgHom ℂ (R n m) (U S)

theorem label (σ : Orderings m) (p : R n m) :
    act σ S (coords S p) = coords S (qPoly σ p) :=
  Subtype.ext (perm_embed σ p)

theorem constant (σ : Orderings m) (x : A S) :
    act σ S (includeBase S x) = includeBase S x := Subtype.ext (x.property.2 σ)

variable {L : Type} [Field L] [Algebra ℂ L]

theorem lift_pair [IsAlgClosed L] (hS : S.Nonempty) (hT : T.Nonempty)
    (e : Product S T →ₐ[ℂ] L) (he : cycles S T ≤ RingHom.ker e.toRingHom) :
    ∃ (f : U S →+* L) (g : U T →+* L) (q : R n m →ₐ[ℂ] L),
      (∀ x, f (includeBase S x) = e (left S T x)) ∧
      (∀ y, g (includeBase T y) = e (right S T y)) ∧
      (∀ r, f (coords S r) = q r) ∧ (∀ r, g (coords T r) = q r) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  obtain ⟨f,hf⟩ := Cycle.lift_point hS (e.comp (left S T))
  obtain ⟨g,hg⟩ := Cycle.lift_point hT (e.comp (right S T))
  have eq (r : Symmetric.B n m) : (f.comp (coords S)) r.val = (g.comp (coords T)) r.val := by
    change f (includeBase S (Symmetric.chow S r)) = g (includeBase T (Symmetric.chow T r))
    rw [hf,hg,AlgHom.comp_apply,AlgHom.comp_apply]
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact he (Ideal.subset_span ⟨r,rfl⟩)
  obtain ⟨σ,hσ⟩ := (Symmetric.quotient_iff _ _).mp eq
  refine ⟨f.toRingHom.comp (act σ S),g.toRingHom,g.comp (coords T),?_,hg,?_,fun _ => rfl⟩
  · intro x
    rw [RingHom.comp_apply,constant]
    exact hf x
  · intro r
    rw [RingHom.comp_apply,label]
    exact DFunLike.congr_fun hσ r

end IsoComm.V23.Pair
