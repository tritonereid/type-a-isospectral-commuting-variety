import Proof.V24SingleMarkUnit
import Proof.V24SingleMarkOrdered
import Proof.V24TautGlobals

/-!
# The unmarked structure sheaf on the ordered correspondence

The section defining the isomorphism is the pullback of the constant
polynomial one. Thus units on the charts agree without a scalar choice.
-/

noncomputable section
namespace IsoComm.V23.SingleMark
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 300000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}
open AlgebraicGeometry CategoryTheory TensorProduct V19.Hilb.Glued V19.Hilb.Geometric
  V19.Hilb.Smooth V19.Hilb.Affine.Descent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsoComm.V23.Taut

open V19.Cech.Direct

def unitSection (n m : ℕ) : Γ(unmarked n m,⊤) :=
  polynomialPull n ∅ (polyPack n ∅ 1)

def unitChart (hS : S.Nonempty) :
    U S ≃ₗ[U S] Hilb.Affine.Sec (orderedMap S hS) (unmarked n m) :=
  (LinearEquiv.ofBijective (incidence S ∅).mkQ
    ⟨(injective_iff_map_eq_zero _).mpr (fun p hp => by
      have h := (Submodule.Quotient.mk_eq_zero _).mp hp
      rw [Taut.empty,Submodule.mem_bot] at h
      exact h),(incidence S ∅).mkQ_surjective⟩).trans (orderedRead hS ∅)

lemma unitChart_one (hS : S.Nonempty) :
    unitChart hS 1 = raw (unmarked n m) (show orderedMap S hS ''ᵁ ⊤ ≤ ⊤ from le_top)
      (unitSection n m) := by
  have h := polynomialPull_value hS (1 : R n m) ∅
  rw [map_one (exchange n m),map_one (inc S)] at h
  exact h.symm

theorem unitSection_iso (n m : ℕ) :
    IsIso (sectionMorph (M := unmarked n m) (unitSection n m)) := by
  have : (unmarked n m).IsQuasicoherent := orderedSheaf_qc _
  exact check_atlas (C := uAtlas m n) _ fun i =>
    trivialize_chart (orderedMap i.val i.property) (unitSection n m) (unitChart i.property)
      (unitChart_one i.property)

def structureIso (n m : ℕ) :
    structureModule (Glued.ordered m n) ≅ unmarked n m :=
  have := unitSection_iso n m
  asIso (sectionMorph (M := unmarked n m) (unitSection n m))


end IsoComm.V23.SingleMark
