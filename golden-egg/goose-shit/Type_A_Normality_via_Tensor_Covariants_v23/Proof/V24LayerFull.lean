import Proof.V24LayerLocal
import Proof.V24LayerPiece
import Proof.V24BoundsModules

/-! # The cohomological bounds on the entire reduced complement

The opens around the individual strata need not form a disjoint family
in the ambient scheme. They are used only near the closed complement.
There the support of each local calculation agrees with the support
of the global calculation.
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

open Comparison Support

lemma in_range {α : Type} [DecidableEq α] (s : Stratum n m α) (y : stage n m s.rank)
    (h : prime y ∈ s.locus) : y ∈ Set.range (inclusion s) := by
  rw [← range_stratum] at h
  obtain ⟨z,hz⟩ := h
  exact ⟨z,(U n m s.rank).ι.isOpenEmbedding.injective hz⟩

abbrev onStage (r : ℕ) (K : DerivedCategory.Plus (space n m).Modules) :=
  (onOpen (U n m r)).obj K

variable (K : DerivedCategory.Plus (space n m).Modules)

lemma assemble_upper {b : ℕ} (hb : 0 < b) (hr : b ≤ r)
    (h : ∀ p : Ambient n m, let s := PrimeStratum p.asIdeal
       b ≤ s.rank → Closed.Upper (inclusion s) (layer s K) s.rank) :
    Closed.Upper (inc n m r) (onStage r K) r := by
  apply (Closed.upper_iff _ _ _).mpr
  intro a ha y hy
  obtain ⟨p,hp⟩ : ∃ p : Ambient n m, prime y = p := ⟨_,rfl⟩
  have eq : (PrimeStratum p.asIdeal).rank = r := by
    rw [← hp]
    exact (at_closed (by omega) y).mp hy
  subst r
  exact (Closed.upper_iff _ _ _).mp (h p hr) a ha y
    (in_range _ _ (by rw [hp]; rfl))

lemma assemble_lower {b : ℕ} (hb : 0 < b) (hr : b ≤ r)
    (h : ∀ p : Ambient n m, let s := PrimeStratum p.asIdeal
       b ≤ s.rank → Closed.Lower (inclusion s) (layer s K) s.rank) :
    Closed.Lower (inc n m r) (onStage r K) r := by
  apply (Closed.lower_iff _ _ _).mpr
  intro a ha y hy
  obtain ⟨p,hp⟩ : ∃ p : Ambient n m, prime y = p := ⟨_,rfl⟩
  have eq : (PrimeStratum p.asIdeal).rank = r := by
    rw [← hp]
    exact (at_closed (by omega) y).mp hy
  subst r
  let s := PrimeStratum p.asIdeal
  have loc : prime y ∈ s.locus := by rw [hp]; rfl
  refine Closed.stalk_transfer _ (Ringed.complement (inclusion s)) (around s) _ _ ?_ y
    (mem_around s y loc) ((Closed.lower_iff _ _ _).mp (h p hr) a ha y (in_range s y loc))
  rw [compl, Ringed.stratum_complement]
  exact away_near s (by dsimp [s]; omega)

theorem equation8 (n m : ℕ) (hr : 2 ≤ r) :
    Closed.Upper (inc n m r) (onStage r (covPlus n m)) r ∧
    Closed.Upper (inc n m r) (onStage r (transformPlus n m)) r ∧
    Closed.Lower (inc n m r) (onStage r (covPlus n m)) r ∧
    Closed.Lower (inc n m r) (onStage r (transformPlus n m)) r :=
  ⟨assemble_upper _ (by decide : 0 < 2) hr fun _ h => (equation8_modules _ h).1,
    assemble_upper _ (by decide : 0 < 2) hr fun _ h => (equation8_modules _ h).2.1,
    assemble_lower _ (by decide : 0 < 2) hr fun _ h => (equation8_modules _ h).2.2.1,
    assemble_lower _ (by decide : 0 < 2) hr fun _ h => (equation8_modules _ h).2.2.2⟩

end IsoComm.V23.Layers
