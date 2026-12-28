import Proof.V24SingleMarkProduct
import Proof.V19SymmLocal
import Proof.V19DepthOpen

/-!
# The open excluding unwanted incidences

The vanishing criterion is valid at every prime. A common polynomial
denominator vanishes on all the unwanted diagonal unions at once.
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

open TopologicalSpace

abbrev Avoid (n : ℕ) (D : Finset (Fin m)) (b : R n m) : Prop :=
  ∀ j ∉ D, b ∈ graphIdeal n {j}

def awayFromOthers (n : ℕ) (D : Finset (Fin m)) : (Spec (targetRing n m)).Opens :=
  ⨆ b : {b : R n m // Avoid n D b}, PrimeSpectrum.basicOpen b.val

variable (p : PrimeSpectrum (R n m))

lemma clearing :
    p ∈ awayFromOthers n D ↔ ∃ b ∈ p.asIdeal.primeCompl, Avoid n D b := by
  rw [awayFromOthers,Opens.mem_iSup]
  exact ⟨fun ⟨b,hb⟩ => ⟨b,hb,b.property⟩,fun ⟨b,hb,h⟩ => ⟨⟨b,h⟩,hb⟩⟩

theorem mem_away :
    p ∈ awayFromOthers n D ↔ (PrimeStratum p.asIdeal).hits ⊆ D := by
  rw [clearing]
  constructor
  · rintro ⟨b,hb,he⟩ j hj
    by_contra h
    obtain ⟨c,hc,hm⟩ := V19.Cx.Symm.exists_match p.asIdeal
    have h₀ := graphIdeal_mono n (Finset.singleton_subset_iff.mpr hj) (he j h)
    exact V19.Cx.Symm.outside hm hb (mem_graphIdeal.mp h₀ c hc)
  · intro hD
    obtain ⟨b,hb,he⟩ := V19.Cx.Symm.good_denominator p.asIdeal
    refine ⟨b,hb,fun j hj => mem_graphIdeal.mpr ?_⟩
    intro c hc
    exact he c _ hc fun hm => hj (hD (hm.subset_hits hc (Finset.mem_singleton_self _)))

theorem mem_away_single (i : Fin m) :
    p ∈ awayFromOthers n {i} ↔
      ∀ j, j ≠ i → ∀ k, (PrimeStratum p.asIdeal).p j ≠ (PrimeStratum p.asIdeal).z k := by
  rw [mem_away]
  constructor
  · exact fun h j hj k hk => hj (Finset.mem_singleton.mp (h
      (((PrimeStratum p.asIdeal).mem_hits j).mpr ⟨k,hk.symm⟩)))
  · intro h j hj
    rw [Finset.mem_singleton]
    obtain ⟨k,hk⟩ := ((PrimeStratum p.asIdeal).mem_hits j).mp hj
    exact not_not.mp fun hn => h j hn k hk.symm

theorem on_stratum {α : Type*} [DecidableEq α] {s : Stratum n m α}
    (hs : s.hits ⊆ D) (hp : p ∈ s.locus) : p ∈ awayFromOthers n D := by
  apply (mem_away p).mpr
  intro j hj
  obtain ⟨k,hk⟩ := ((PrimeStratum p.asIdeal).mem_hits j).mp hj
  exact hs ((s.mem_hits j).mpr ⟨k,((s.mem_locus p).mp hp (.inl k) (.inr j)).mp hk⟩)

lemma avoid_chart {b : R n m} (hb : Avoid n D b) (S : Finset (Fin (count m n))) :
    (chartHom S b) ^ Dᶜ.card ∈ idealProduct S Dᶜ := by
  rw [← Finset.prod_const]
  apply Ideal.prod_mem_prod
  intro j hj
  rw [← Taut.single]
  exact (comap_inc S b).mpr (hb j (Finset.mem_compl.mp hj))

lemma restore {b : R n m} (hb : Avoid n D b) (x : idealProduct S D) :
    (chartHom S b) ^ Dᶜ.card * x.val ∈ idealProduct S E := by
  apply smaller (universal S) (Finset.subset_univ E)
  rw [← Finset.prod_compl_mul_prod D]
  exact Ideal.mul_mem_mul (avoid_chart hb S) x.property


end IsoComm.V23.SingleMark
