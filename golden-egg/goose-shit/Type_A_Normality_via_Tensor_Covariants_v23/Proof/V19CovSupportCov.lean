import Proof.V19CovSupportTrace

/-!
# Support estimates on the polynomial and covariant complexes

Positive-degree cohomology starts in rank i+1. The input trace image
and the polynomial complex start one stratum farther in rank.
-/

noncomputable section
namespace IsoComm.V19.Edge
open Cx CategoryTheory DerivedCategory Hyper Hilb
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
variable {n m r : ℕ}

theorem cov_support (i : ℕ) (hi : 0 < i) :
    ∀ p ∈ Module.support (R n m) (Hyper.H (covCube n m).complex i),
      i+1 ≤ (PrimeStratum p.asIdeal).rank := by
  intro p hp
  cases i with
  | zero => omega
  | succ i =>
    by_contra! he
    exact cube_avoid (X := covCube n m) p
      (stalk_exact p.asIdeal i ((PrimeStratum p.asIdeal).hits_le.trans (by omega))) hp

theorem cov_trace_support (i : ℕ) (hi : 0 < i) :
    ∀ p ∈ Module.support (R n m)
      (LinearMap.range (Hmap (∑ τ : Orderings m, (permute n τ).map) i).hom),
      i+2 ≤ (PrimeStratum p.asIdeal).rank := by
  intro p hp
  cases i with
  | zero => omega
  | succ i =>
    by_contra! he
    exact cube_trace (toPoly n m) (fromPoly n m) p i (permute n)
      (fromPoly_loc_toPoly p.asIdeal.primeCompl (i+1))
      (Symm.lemma42_poly p.asIdeal i (by omega)) hp

theorem poly_support (i : ℕ) (hi : 0 < i) :
    ∀ p ∈ Module.support (R n m) (Hyper.H (polyCube n m).complex i),
      i+2 ≤ (PrimeStratum p.asIdeal).rank := by
  intro p hp
  cases i with
  | zero => omega
  | succ i =>
    by_contra! he
    exact cube_avoid (X := polyCube n m) p (Symm.lemma42_poly p.asIdeal i (by omega)) hp

lemma poly_retract (n m : ℕ) :
    (fromPoly n m).map ≫ (toPoly n m).map = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact ModuleCat.hom_ext (LinearMap.ext (toPoly_fromPoly i))

theorem poly_lower [NeZero n] (N : ModuleCat.{0} (R n m))
    (hs : ∀ p ∈ Module.support (R n m) N, r ≤ (PrimeStratum p.asIdeal).rank)
    (a : ℤ) (ha : a < r) :
    Subsingleton ((singleFunctor _ a).obj N ⟶ image (polyCube n m).complex) := by
  constructor
  intro f g
  have h := (cov_lower N hs a ha).elim
    (f ≫ imageMap (fromPoly n m).map) (g ≫ imageMap (fromPoly n m).map)
  have e := congrArg (· ≫ imageMap (toPoly n m).map) h
  rwa [Category.assoc,Category.assoc,← imageMap_comp,poly_retract,imageMap_id,
    Category.comp_id,Category.comp_id] at e

end IsoComm.V19.Edge
