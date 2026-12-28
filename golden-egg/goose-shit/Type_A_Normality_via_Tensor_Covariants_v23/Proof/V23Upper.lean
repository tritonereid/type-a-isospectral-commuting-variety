import Proof.V23Trace

/-! # Upper vanishing estimates on the derived cohomology stalks -/

noncomputable section
namespace IsoComm.V23
open V19 V19.Cx V19.Hilb V19.Hyper CategoryTheory DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
variable {n m : ℕ}

/-- The stalk of the fixed part of cohomology, written as the
submodule of elements fixed by all the localized input permutations. -/
def fixedStalk (K : Hyper.Complex (R n m)) (u : Orderings m → (K ⟶ K))
    (p : PrimeSpectrum (R n m)) (a : ℕ) :
    Submodule (Localization.AtPrime p.asIdeal) (StalkH K p a) where
  carrier := {x | ∀ τ, stalkAction p a (u τ) x = x}
  zero_mem' _ := map_zero _
  add_mem' hx hy τ := by rw [map_add,hx τ,hy τ]
  smul_mem' c _ hx τ := by rw [map_smul,hx τ]

lemma fixed_vanish (K : Hyper.Complex (R n m)) (u : Orderings m → (K ⟶ K))
    (p : PrimeSpectrum (R n m)) (a : ℕ)
    (h : p ∉ Module.support (R n m) (LinearMap.range (Hmap (∑ τ, u τ) a).hom)) :
    Subsingleton (fixedStalk K u p a) :=
  ⟨fun x y => Subtype.ext ((average p a u h x.val x.property).trans
     (average p a u h y.val y.property).symm)⟩

open Hilb.Compare

/-- Lemma 4.7 holds at every point of rank at least two, including
those outside the mixed incidence locus. -/
theorem lemma47 (p : PrimeSpectrum (R n m)) (hr : 2 ≤ (PrimeStratum p.asIdeal).rank) :
    (∀ a, (PrimeStratum p.asIdeal).rank ≤ a → Subsingleton (StalkH (T n m) p a)) ∧
    (∀ a, (PrimeStratum p.asIdeal).rank - 1 ≤ a →
      Subsingleton (fixedStalk (T n m)
        (fun τ => Cech.cochainMap (inputS Finset.univ τ)) p a)) ∧
    (∀ a, (PrimeStratum p.asIdeal).rank - 1 ≤ a →
      Subsingleton (fixedStalk (C n m) (fun τ => (permute n τ).map) p a)) := by
  refine ⟨fun a ha => Module.notMem_support_iff.mp ?_,
    fun a ha => fixed_vanish _ _ _ _ ?_,fun a ha => fixed_vanish _ _ _ _ ?_⟩
  · intro hp
    have := Edge.twist_support a (by omega) p hp
    omega
  · intro hp
    have := Edge.twist_trace_support a (by omega) p hp
    omega
  · intro hp
    have := Edge.cov_trace_support a (by omega) p hp
    omega

end IsoComm.V23
