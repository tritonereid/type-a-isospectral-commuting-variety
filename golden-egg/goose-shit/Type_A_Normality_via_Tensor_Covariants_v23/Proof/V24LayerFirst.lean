import Proof.V24LayerUnique
import Proof.V23AtlasMain

/-! # The normalized comparison and the first layer

The comparison constructed by the independent algebraic calculation
is defined on the entire ambient space. Its uniqueness follows by
restriction to the distinct configuration locus. The first layer
uses the positive-degree support estimate for the covariant complex.
-/

noncomputable section
namespace IsoComm.V23.Layers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open V19 V19.Cx V19.Stratum Parts
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 590000
set_option synthInstance.maxHeartbeats 82000
variable {n m r : ℕ}

open Comparison Support Sheaves

def comparison (n m : ℕ) : object n m .covariants ≅ object n m .transform :=
  ObjectProperty.isoMk _ (geometricComparison n m)

theorem comparison_spec (n m : ℕ) :
    DerivedCategory.Plus.ι.mapIso (comparison n m) = geometricComparison n m := rfl

lemma positive_cov {α : Type} [DecidableEq α] (s : Stratum n m α) (h : 1 ≤ s.rank) :
    Closed.Upper (inclusion s) (layer s (covPlus n m)) s.rank := by
  apply upper_ring
  intro a ha
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
  refine Upper.restrictedH_zero (ambient n m) (Upper.openMap s) (Upper.stratumMap s) (q : ℤ)
    (covariants n m) ?_
  intro z
  exact cov_at (Upper.stratumPrime s z) q (by omega) (by rw [Upper.rank_stratum]; omega)

lemma first_upper (n m : ℕ) (k : Kind) :
    Closed.Upper (inc n m 1) (term n m 1 k) (1 : ℤ) := by
  have hc : Closed.Upper (inc n m 1) (term n m 1 .covariants) (1 : ℤ) :=
    assemble_upper (covPlus n m) (b:=1) (by decide) le_rfl fun _ h => positive_cov _ h
  cases k
  · exact hc
  · intro a ha
    let e := (onOpen (U n m 1)).mapIso (comparison n m)
    exact (hc a ha).of_iso ((Ringed.pull (inc n m 1)).mapIso
      ((homologyFunctor _ a).mapIso (DerivedCategory.Plus.ι.mapIso e.symm)))

lemma first_lower (n m : ℕ) (l : Kind) :
    Closed.Lower (inc n m 1) (term n m 1 l) (1 : ℤ) := by
  cases l
  · exact assemble_lower (covPlus n m) (b:=1) (by decide) le_rfl
      fun _ _ => lower_ring _ _ (cov_lower _)
  · exact assemble_lower (transformPlus n m) (b:=1) (by decide) le_rfl
      fun _ _ => lower_ring _ _ (transform_lower _)

theorem first_injective (n m : ℕ) (k l : Kind) :
    Function.Injective (fun f : term n m 1 k ⟶ term n m 1 l =>
      (onOpen (previous n m 1)).map f) := by
  have h := Closed.separated _ _ _ _ (first_upper n m k) (first_lower n m l)
  rw [compl] at h
  exact restriction_injective _ h

theorem distinct_injective (n m : ℕ) (k l : Kind) :
    Function.Injective (fun f : object n m k ⟶ object n m l =>
      (onOpen (U n m 0)).map f) := by
  intro f g h
  by_cases he : n + m = 0
  · apply agreement_top
    rw [he]
    exact h
  exact unique (by omega) k l (first_injective n m k l
    ((previous_agreement (r:=1) f g).mp h))

end IsoComm.V23.Layers
