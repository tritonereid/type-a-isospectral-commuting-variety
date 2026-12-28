import Proof.V19CxFramePoint
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Ordering a geometric point of an unordered chart

Finite faithful flatness gives a nonempty finite geometric fibre. A
maximal ideal of that fibre therefore gives an ordering over the original
algebraically closed field.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Cycle
open Smooth
open scoped Classical TensorProduct
variable {k : Type*} [Field k] [IsAlgClosed k]

lemma lift_finite {A U : Type*} [CommRing A] [CommRing U] [Algebra A U]
    [Module.Finite A U] [Module.FaithfullyFlat A U] (f : A →+* k) :
    ∃ g : U →+* k, ∀ x, g (algebraMap A U x) = f x := by
  let := f.toAlgebra
  obtain ⟨P,hP⟩ := Ideal.exists_maximal (k ⊗[A] U)
  have : Module.Finite k (k ⊗[A] U) := Module.Finite.base_change A k U
  let w : (k ⊗[A] U) ⧸ P →ₐ[k] k := IsAlgClosed.lift
  let q := w.comp (Ideal.Quotient.mkₐ k P)
  let h := (q.restrictScalars A).comp (Algebra.TensorProduct.includeRight (A:=k))
  exact ⟨h.toRingHom, h.commutes⟩

variable [Algebra ℂ k] {n m : ℕ} {S : Finset (Fin (count n m))}

lemma lift_point (hS : S.Nonempty) (f : A S →ₐ[ℂ] k) :
    ∃ g : U S →ₐ[ℂ] k, ∀ x, g (includeBase S x) = f x := by
  have := Procesi.finite hS
  have := External.faithful hS
  obtain ⟨g,hg⟩ := lift_finite (U:=U S) f.toRingHom
  exact ⟨{ __ := g, commutes' := fun c => (hg (algebraMap ℂ (A S) c)).trans (f.commutes c) },hg⟩

end IsoComm.V19.Hilb.Cycle
