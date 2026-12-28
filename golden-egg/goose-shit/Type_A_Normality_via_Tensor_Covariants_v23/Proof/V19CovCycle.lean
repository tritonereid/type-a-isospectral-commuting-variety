import Proof.V19CovCycleEval
import Proof.V19CovCycleLift
import Proof.V19CovCycleOrbit

/-!
# The weighted cycle formula in Definition 3.1

On every determinant chart, choose any representative of the geometric
image under Hilbert–Chow. Its entries evaluate the universal quotient.
Their support is the entire spectrum of the finite subscheme, each point
occurring with the length of its local ring.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Cycle
open Smooth Hilb.Frame Cx Coloring
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {n m : ℕ} {S : Finset (Fin (count n m))} {k : Type*}
    [Field k] [Algebra ℂ k] [IsAlgClosed k] [CharZero k]
    (a : ↥S) (f : A S →ₐ[ℂ] k)

def representative (f : A S →ₐ[ℂ] k) (u : R n m →ₐ[ℂ] k) : Prop :=
  ∀ r : Symmetric.B n m, f (Symmetric.chow S r) = u r.val

def coords (g : U S →ₐ[ℂ] k) : R n m →ₐ[ℂ] k :=
  g.comp { __ := inc S, commutes' := fun _ => rfl }

omit [CharZero k] in
theorem exists_representative (hS : S.Nonempty) (f : A S →ₐ[ℂ] k) :
    ∃ u : R n m →ₐ[ℂ] k, representative f u := by
  obtain ⟨g,hg⟩ := lift_point hS f
  exact ⟨coords g, fun r => (hg (Symmetric.chow S r)).symm⟩

omit [IsAlgClosed k] in
lemma reordered (u : R n m →ₐ[ℂ] k) (hu : representative f u) (g : U S →ₐ[ℂ] k)
    (hg : ∀ x, g (includeBase S x) = f x) :
    ∃ σ : Orderings m, (coords g).comp (qPoly σ) = u := by
  exact (Symmetric.quotient_iff _ _).mp (fun r => (hg (Symmetric.chow S r)).trans (hu r))

theorem weighted_cycle (a : ↥S) (f : A S →ₐ[ℂ] k)
    (u : R n m →ₐ[ℂ] k) (hu : representative f u) :
    ∃ e : Fin m → E a f →ₐ[k] k,
      (∀ i p, e i (Ideal.Quotient.mk _ p) =
        MvPolynomial.aeval ![u (px n i),u (py n i)] p) ∧
      Function.Surjective (fun i => point (e i)) ∧
      ∀ p : PrimeSpectrum (E a f), Module.length (loc p) (loc p) =
        ((Finset.univ.filter fun i => point (e i) = p).card : ℕ∞) := by
  have := finite a f
  obtain ⟨g,hg⟩ := lift_point ⟨_,a.property⟩ f
  obtain ⟨σ,rfl⟩ := reordered f u hu g hg
  let e := fun i => evaluate a f g hg (σ i)
  have ht (x : E a f) : LinearMap.trace k (E a f) (LinearMap.mul k (E a f) x) =
      ∑ i, e i x :=
    (trace_evaluate a f g hg x).trans (Equiv.sum_comp σ (fun j => evaluate a f g hg j x)).symm
  refine ⟨e,?_,surjective e ht,length_eq e ht⟩
  intro i p
  unfold e
  rw [evaluate_mk,rawEval,AlgHom.comp_apply,AlgHom.comp_apply,q_px,q_py]
  rfl

end IsoComm.V19.Hilb.Cycle
