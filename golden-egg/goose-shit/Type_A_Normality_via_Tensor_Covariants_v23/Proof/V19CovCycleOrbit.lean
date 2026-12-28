import Proof.V19CovChowReduction
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Geometric orbits of the symmetric quotient

The orbit sums determine the multiset of evaluation homomorphisms by
linear independence of distinct characters. In particular two geometric
tuples define the same point of the quotient precisely up to relabelling.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Symmetric
open Cx Coloring
open scoped Classical
variable {k : Type*} [Field k] [Algebra ℂ k] {n m : ℕ}

def multiset (f : R n m →ₐ[ℂ] k) : (R n m →ₐ[ℂ] k) →₀ k :=
  ∑ σ : Orderings m, Finsupp.single (f.comp (qPoly σ)) 1

lemma multiset_repr (f : R n m →ₐ[ℂ] k) :
    Finsupp.linearCombination k AlgHom.toLinearMap (multiset f) =
      ∑ σ : Orderings m, (f.comp (qPoly σ)).toLinearMap := by
  simp [multiset]

lemma multiset_apply [CharZero k] (f g : R n m →ₐ[ℂ] k) :
    multiset f g ≠ 0 ↔ ∃ σ : Orderings m, f.comp (qPoly σ) = g := by
  simp [multiset,Finsupp.single_apply]
  exact exists_congr fun _ => eq_comm

theorem quotient_iff [CharZero k] (f g : R n m →ₐ[ℂ] k) :
    (∀ r : B n m, f r.val = g r.val) ↔ ∃ σ : Orderings m, f.comp (qPoly σ) = g := by
  constructor
  · intro h
    have he : multiset f = multiset g := by
      apply linearIndependent_algHom_toLinearMap ℂ (R n m) k
      rw [multiset_repr,multiset_repr]
      apply LinearMap.ext
      intro p
      have hp : f (∑ σ : Orderings m, qPoly σ p) = g (∑ σ : Orderings m, qPoly σ p) :=
        h ⟨_,trace_poly p⟩
      simpa only [map_sum,LinearMap.sum_apply,AlgHom.toLinearMap_apply,AlgHom.comp_apply] using hp
    rw [← multiset_apply,he,multiset_apply]
    exact ⟨1,AlgHom.ext fun p => congrArg g (q_id p)⟩
  · rintro ⟨σ,rfl⟩ r
    exact congrArg f (r.property σ).symm

end IsoComm.V19.Hilb.Symmetric
