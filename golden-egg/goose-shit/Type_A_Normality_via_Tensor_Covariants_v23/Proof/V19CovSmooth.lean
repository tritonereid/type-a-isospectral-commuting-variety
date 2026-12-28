import Proof.V19CovSmoothGeneric
import Proof.V19CovSmoothRegular

/-!
# Strict depth on ordered Hilbert charts

The normalized frame gives the tangent bound on the invariant chart.
Dual vector fields cut out a regular sequence of the expected length at
its local ring. Finite projectivity of the ordered chart transports the
sequence to every prime lying above it.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open IsLocalRing RingTheory.Sequence
open scoped Classical

namespace Smooth

theorem transfer {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
    [Module.Flat B C] (p : Ideal B) [p.IsPrime] (q : Ideal C) [q.IsPrime] [q.LiesOver p]
    {r : ℕ} (l : List (Localization.AtPrime p)) (hl : l.length = r+1)
    (hm : ∀ x ∈ l, x ∈ maximalIdeal (Localization.AtPrime p))
    (hr : IsWeaklyRegular (Localization.AtPrime p) l) :
    ∃ u : List (Localization.AtPrime q), u.length = r+1 ∧
      (∀ x ∈ u, x ∈ maximalIdeal (Localization.AtPrime q)) ∧
        IsWeaklyRegular (Localization.AtPrime q) u := by
  let := Localization.AtPrime.algebraOfLiesOver p q
  let f := algebraMap (Localization.AtPrime p) (Localization.AtPrime q)
  refine ⟨l.map f,by rw [List.length_map,hl],?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact IsLocalRing.map_maximalIdeal_le f (Ideal.mem_map_of_mem _ (hm x hx))
  · exact (isWeaklyRegular_map_algebraMap_iff _ _ _).mpr (Depth.flat_transfer hr)

end Smooth

open Smooth
variable {n m : ℕ}

set_option synthInstance.maxHeartbeats 100000 in
theorem strict_depth (S : Finset (Fin (count n m))) (hS : S.Nonempty)
    (q : Ideal (U S)) [q.IsPrime] (r : ℕ)
    (h : ringKrullDim (U S ⧸ q) + r < (↑(2*(m+n)) : WithBot ℕ∞)) :
    ∃ l : List (Localization.AtPrime q), l.length = r+1 ∧
      (∀ x ∈ l, x ∈ maximalIdeal (Localization.AtPrime q)) ∧
        IsWeaklyRegular (Localization.AtPrime q) l := by
  let a : ↥S := ⟨hS.choose,hS.choose_spec⟩
  let p := q.under (A S)
  have : q.LiesOver p := (Ideal.liesOver_iff _ _).mpr rfl
  have := finite_type a
  have := Procesi.finite hS
  have := Procesi.flat hS
  rw [integral_quot_dim (A S) q] at h
  obtain ⟨l,hl,hm,hr⟩ := local_depth ℂ (K n m) (B := A S) Subtype.val_injective p
    (2*(m+n)) r h (chart_bound a p.ResidueField) ⟨(chart_bound a _).1,generic_rank a⟩
  exact transfer p q l hl hm hr

end IsoComm.V19.Hilb
