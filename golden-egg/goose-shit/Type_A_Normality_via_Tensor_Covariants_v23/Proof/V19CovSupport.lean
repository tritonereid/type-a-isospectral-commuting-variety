import Proof.V19CovSupportCov
import Proof.V19CxTwistEmpty

/-!
# Support of the geometric complexes

Outside incidence the transform has no positive cohomology. In the
borderline stratum the spectator points are distinct. Taking input
traces excludes that stratum as well.
-/

noncomputable section
namespace IsoComm.V19.Edge
open Cx CategoryTheory DerivedCategory Hyper Hilb
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
variable {n m : ℕ}

lemma twist_geometry (i : ℕ) (hi : 0 < i)
    (p : PrimeSpectrum (R n m))
    (hp : p ∈ Module.support (R n m) (Hyper.H (twist m (Finset.univ : Finset (Fin n))).complex i)) :
    (∃ k j, (PrimeStratum p.asIdeal).p k = (PrimeStratum p.asIdeal).z j) ∧
      i ≤ (PrimeStratum p.asIdeal).pfiber := by
  constructor
  · by_contra! he
    exact cover_avoid (X := twist m (Finset.univ : Finset (Fin n))) p hi
      (twist_nohit p.asIdeal he i hi) hp
  · by_contra! he
    exact cover_avoid (X := twist m (Finset.univ : Finset (Fin n))) p hi
      (twist_vanish p.asIdeal _ i he) hp

theorem twist_support (i : ℕ) (hi : 0 < i) :
    ∀ p ∈ Module.support (R n m) (Hyper.H (twist m (Finset.univ : Finset (Fin n))).complex i),
      i+1 ≤ (PrimeStratum p.asIdeal).rank := by
  intro p hp
  obtain ⟨h,he⟩ := twist_geometry i hi p hp
  exact he.trans_lt ((PrimeStratum p.asIdeal).fiber_lt h)

theorem twist_injective (i : ℕ) (hi : 0 < i) :
    ∀ p ∈ Module.support (R n m) (Hyper.H (twist m (Finset.univ : Finset (Fin n))).complex i),
      (PrimeStratum p.asIdeal).rank = i+1 → Function.Injective (PrimeStratum p.asIdeal).z := by
  intro p hp hr
  obtain ⟨h,he⟩ := twist_geometry i hi p hp
  rcases (PrimeStratum p.asIdeal).fiber_cases h with hl|⟨_,_,hz⟩
  · omega
  · exact hz

lemma plain_stalk (i : ℕ) (hi : 0 < i) (p : PrimeSpectrum (R n m))
    (hr : (PrimeStratum p.asIdeal).rank ≤ i+1) :
    Subsingleton ((plain m (Finset.univ : Finset (Fin n))).H p.asIdeal.primeCompl i) := by
  by_cases h : ∃ k j, (PrimeStratum p.asIdeal).p k = (PrimeStratum p.asIdeal).z j
  · exact lemma42_plain p.asIdeal _ h i hi hr
  push Not at h
  exact plain_nohit p.asIdeal h i hi

theorem plain_support (i : ℕ) (hi : 0 < i) :
    ∀ p ∈ Module.support (R n m) (Hyper.H (plain m (Finset.univ : Finset (Fin n))).complex i),
      i+2 ≤ (PrimeStratum p.asIdeal).rank := by
  intro p hp
  by_contra! he
  exact cover_avoid (X := plain m (Finset.univ : Finset (Fin n))) p hi
    (plain_stalk i hi p (by omega)) hp

theorem twist_trace_support (i : ℕ) (hi : 0 < i) :
    ∀ p ∈ Module.support (R n m) (LinearMap.range
      (Hmap (∑ τ : Orderings m, Cech.cochainMap
        (inputS (Finset.univ : Finset (Fin n)) τ)) i).hom),
      i+2 ≤ (PrimeStratum p.asIdeal).rank := by
  intro p hp
  by_contra! he
  exact cover_trace (atOne m (Finset.univ : Finset (Fin n))) (liftOne m _) p i hi
    (inputS _) (liftOne_loc_atOne _ _ (i+1)) (plain_stalk i hi p (by omega)) hp

end IsoComm.V19.Edge
