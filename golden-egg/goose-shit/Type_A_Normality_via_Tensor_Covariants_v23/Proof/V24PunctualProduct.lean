import Proof.V24PunctualChow
import Proof.V24PunctualMultiplicity

/-! # Decomposition into reduced Hilbert–Chow fibers -/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Hilb.Frame
open scoped Classical
set_option synthInstance.maxHeartbeats 20000
set_option maxHeartbeats 150000
variable {k : Type} [Field k]
variable {n m : ℕ} {ι : Type} [Fintype ι] [Algebra ℂ k]
    {c : ι → Fin 2 → k} {v : Fin m → ι} (u : R n m →ₐ[ℂ] k)

abbrev hilbertFactors (c : ι → Fin 2 → k) (v : Fin m → ι) (i : ι) :=
  punctualHilbert (c i) (multiplicities v i)

abbrev supportFactors (x : Fin m → Fin 2 → k) (p : Set.range x) :=
  punctualHilbert p.val (multiplicity x p)

/-- The factors are the reduced Hilbert–Chow fibers for the cycles dᵢ[pᵢ]. -/
def splitHilbert [IsAlgClosed k] (hc : Function.Injective c) (hs : Function.Surjective v)
    (hv : ∀ j, c (v j) = tuple u j) :
    reduced u ≅ ∏ᶜ hilbertFactors c v :=
  productIso u hc hs hv ≪≫ Pi.mapIso (fun i => chowIso (constant (c i) (multiplicities v i)))

/-- The product indexed canonically by the support. -/
def splitSupport [IsAlgClosed k] :
    reduced u ≅ ∏ᶜ supportFactors (tuple u) :=
  splitHilbert u Subtype.val_injective Set.rangeFactorization_surjective (fun _ => rfl)

/-- The source can also be taken to be the reduced Hilbert–Chow fiber. -/
def splitCycle [IsAlgClosed k] :
    chowFiber u ≅ ∏ᶜ supportFactors (tuple u) :=
  (chowIso u).symm ≪≫ splitSupport u

theorem dimension_support :
    topologicalKrullDim (reduced u).left =
      (↑(m - Fintype.card (Set.range (tuple u))) : WithBot ℕ∞) :=
  dimension u Subtype.val_injective Set.rangeFactorization_surjective (fun _ => rfl)

theorem raw_dimension_support :
    topologicalKrullDim (raw u) =
      (↑(m - Fintype.card (Set.range (tuple u))) : WithBot ℕ∞) :=
  (Glued.dimension_reduction _).symm.trans (dimension_support u)

theorem dimension_cycle :
    topologicalKrullDim (chowFiber u).left =
      (↑(m - Fintype.card (Set.range (tuple u))) : WithBot ℕ∞) := by
  let e := (Over.forget _).mapIso (chowIso u)
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.inv.homeomorph.isHomeomorph).trans
    (dimension_support u)

theorem factors_reduced [IsAlgClosed k] (x : Fin m → Fin 2 → k) :
    AlgebraicGeometry.IsReduced (∏ᶜ supportFactors x).left :=
  product_reduced _ (fun p => punctualHilbert_reduced p.val _)

end IsoComm.V19.Hilb.Punctual
