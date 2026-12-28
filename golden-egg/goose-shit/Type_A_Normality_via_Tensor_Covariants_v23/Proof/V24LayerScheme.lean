import Proof.V24RingedSupport
import Proof.V24StratumRange

/-! # The reduced closed layer in the open filtration -/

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

abbrev stage (n m r : ℕ) := (U n m r).toScheme

def previous (n m r : ℕ) : (stage n m r).Opens :=
  (U n m r).ι ⁻¹ᵁ U n m (r-1)

def cut (n m r : ℕ) : (stage n m r).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨(previous n m r : Set (stage n m r))ᶜ,(previous n m r).isOpen.isClosed_compl⟩

abbrev closed (n m r : ℕ) := (cut n m r).subscheme
abbrev inc (n m r : ℕ) := (cut n m r).subschemeι

theorem range_inc :
    Set.range (inc n m r) = (previous n m r : Set (stage n m r))ᶜ := by
  rw [inc,Scheme.IdealSheafData.range_subschemeι,cut,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

theorem compl : Ringed.complement (inc n m r) = previous n m r := by
  apply TopologicalSpace.Opens.ext
  change (Set.range (inc n m r))ᶜ = _
  rw [range_inc,compl_compl]

abbrev prime (y : stage n m r) : Ambient n m := (U n m r).ι y

theorem at_closed (hr : 0 < r) (y : stage n m r) :
    y ∈ Set.range (inc n m r) ↔ (PrimeStratum (prime y).asIdeal).rank = r := by
  rw [range_inc]
  have h : (PrimeStratum (prime y).asIdeal).rank ≤ r := y.property
  change (¬ (PrimeStratum (prime y).asIdeal).rank ≤ r-1) ↔ _
  omega

variable {α : Type} [DecidableEq α] (s : Stratum n m α)

def around : (stage n m s.rank).Opens :=
  (U n m s.rank).ι ⁻¹ᵁ (show (space n m).Opens from ⟨s.neighbourhood,s.open_neighbourhood⟩)

lemma mem_around (y : stage n m s.rank) (hy : prime y ∈ s.locus) :
    y ∈ around s := (show (PrimeStratum (prime y).asIdeal).diagonal = s.diagonal from hy).le

lemma away_near (hr : 0 < s.rank) :
    (around s).ι ⁻¹ᵁ previous n m s.rank =
      (around s).ι ⁻¹ᵁ Parts.away s := by
  ext y
  let x := prime ((around s).ι y)
  have h : (PrimeStratum x.asIdeal).diagonal ≤ s.diagonal := y.property
  change (PrimeStratum x.asIdeal).rank ≤ s.rank - 1 ↔ ¬s.diagonal ≤ x.asIdeal
  rw [s.diagonal_le_iff]
  constructor
  · intro hh he
    have := s.rank_mono he
    omega
  · intro hh
    have := (PrimeStratum x.asIdeal).rank_strict (lt_of_le_not_ge h hh)
    omega

end IsoComm.V23.Layers
