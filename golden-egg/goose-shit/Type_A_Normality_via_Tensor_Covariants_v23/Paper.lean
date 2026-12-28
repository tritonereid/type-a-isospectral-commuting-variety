import Proof.V24BaseOpenMain
import Proof.V24FiberBoundLast
import Proof.V24RepApplication
import Proof.V24ScalarFlat

/-!
# A reader's proof of normality in Theorem 5.2

This file assembles the argument from the intermediate results.
It does not import Proof.Normality or Proof.V24DirectNormal.
The order of the positive tensor power below is m + 1.
-/

noncomputable section
namespace IsoComm.V23.Paper

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules DerivedCategory
open V19 V19.Cech V19.Cech.Direct V19.Hyper
open V19.Cx V19.Hilb V19.Hilb.Glued V19.Hilb.Compare Sheaves
open scoped Classical
attribute [local instance] HasDerivedCategory.standard V19.normAlg V19.normMod
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 140000

theorem normality (n : ℕ) (hn : 0 < n) :
    NormalStalks (glRing n) ∧ NormalStalks (slRing n) := by
  -- Proposition 5.1. Start with the ordering map on the first open.
  -- The diagonal induction extends both arrows and proves they are inverse.
  have compare (d : ℕ) : Nonempty (covariants n d ≅ push5 n d) := by
    obtain ⟨e, _, _⟩ := Induction.iso (k := .covariants) (l := .transform)
      (n := n) (m := d) (by omega) (by decide)
      (BaseOpen.directFirst n d) (BaseOpen.direct_compatible n d)
    exact ⟨DerivedCategory.Plus.ι.mapIso e⟩

  -- Equation (4) bounds each fiber dimension strictly below m + 1.
  -- Transfer vanishing in that degree from (5) to the covariant complex.
  have surj (m : ℕ) : Function.Surjective ((covCube n (m+1)).d m) := by
    obtain ⟨e⟩ := compare (m+1)
    have hz := FiberBound.push5_top n (m+1) (Nat.succ_pos m)
    have hc := hz.of_iso ((homologyFunctor _ _).mapIso e)
    have ha : IsZero (Hyper.H (C n (m+1)) (m+1)) :=
      (FiberBound.zero_sections (A := ring n (m+1)) hc).of_iso
        (Affine.canonical (R := ring n (m+1)) ((m+1 : ℕ) : ℤ) (C n (m+1)))
    exact Last.surj_of_isZero _ ha

  -- The terminal map is the signed sum of insertions from (3).
  have vanish (m : ℕ) : Subsingleton (Top n m) := Last.top_of_surj (surj m)

  -- Lemma 1.3. The entries in all tensor orders span the normalization.
  have span : Cov.EntrySpanning (rho n) := by
    have h := (RationalGL.normalization n).2
    rw [entries_eq] at h
    exact h

  -- Descend each entry by induction, starting with the invariant case.
  -- Spanning then puts every element integral over the ring in the ring.
  have integrallyClosed : IsIntegrallyClosed (Coord n) :=
    Cov.normal_of_vanishing (X_equivariant n) (Y_equivariant n) (Rat n)
      ⟨Xmat n, rfl⟩ ⟨Ymat n, rfl⟩ span (invariant_descent n) vanish

  -- Identify the coordinate ring of the reduced image in Definition 1.1.
  have hgl : NormalStalks (glRing n) := normalStalks_iff.mpr
    (IsIntegrallyClosed.of_equiv (coordinate n).symm.toRingEquiv)

  -- Splitting off the two traces gives faithfully flat descent.
  exact ⟨hgl, Scalars.normal_down hn hgl⟩

#print axioms normality

end IsoComm.V23.Paper

