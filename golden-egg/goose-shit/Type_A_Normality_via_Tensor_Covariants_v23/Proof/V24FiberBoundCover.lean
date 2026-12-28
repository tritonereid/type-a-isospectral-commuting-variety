import Proof.V24FiberBoundOrdered
import Proof.V24FiberBoundAffine
import Proof.V19CovGeoFiber
import Proof.V19CovFiber

/-!
# A short affine cover over a principal neighborhood of any prime

The fiber dimension controls the number of linear forms. Applying the
homogeneous parameter construction in degree one gives equations on
each determinant chart after clearing denominators on the base. Their
finite product cuts out the desired principal neighborhood.
-/

noncomputable section
namespace IsoComm.V23.FiberBound
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open V19 V19.Cech V19.Cech.Direct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 95000


open V19.Cx V19.Hilb V19.Hilb.Glued V19.Hilb.Shrink
variable {n m : ℕ}

abbrev linearOpen (c : Fin (count n m) → ℂ) : (Glued.ordered n m).Opens :=
  (orderedFrame n m).locus (coefficientsOnSource c)

lemma patch_image (i : Fin (count n m)) (c : Fin (count n m) → ℂ) :
    (orderedFrame n m).patch (coefficientsOnSource c) i =
      orderedMap {i} (Finset.singleton_nonempty i) ''ᵁ PrimeSpectrum.basicOpen (form 1 i c) := by
  rw [← form_chart i c]
  refine Eq.trans ?_ (basic_sections (orderedMap {i} (Finset.singleton_nonempty i))
    (single i) (by simp [single, Atlas.opens, orderedMap]) _)
  change (Glued.ordered n m).basicOpen _ =
    (Glued.ordered n m).basicOpen ((readSingle i).inv ((readSingle i).hom _))
  rw [Iso.hom_inv_id_apply]

lemma mem_source (i : Fin (count n m)) (x : PrimeSpectrum (chart i)) (b : R n m) :
    b ∈ (pr₂ n m (orderedMap {i} (Finset.singleton_nonempty i) x)).asIdeal ↔
      algebraMap (R n m) (chart i) b ∈ x.asIdeal := by
  rw [← Scheme.Hom.comp_apply, orderedMap_pr₂]
  rfl

lemma covers {r : ℕ} (c : Fin r → Fin (count n m) → ℂ) (b : Fin (count n m) → R n m)
    (a : ∀ i : Fin (count n m), Fin r → chart i)
    (ha : ∀ i, ∑ k, a i k * form 1 i (c k) = algebraMap (R n m) (chart i) (b i)) :
    pr₂ n m ⁻¹ᵁ PrimeSpectrum.basicOpen (∏ i, b i) ≤ iSup (fun k => linearOpen (c k)) := by
  intro x hx
  obtain ⟨i, y, rfl⟩ := Opens.mem_iSup.mp ((uAtlas n m).covering (show x ∈ ⊤ by trivial))
  have hp : (∏ j, b j) ∉
      (pr₂ n m (orderedMap {i} (Finset.singleton_nonempty i) y)).asIdeal := hx
  have hn : algebraMap (R n m) (chart i) (b i) ∉
      (show PrimeSpectrum (chart i) from y).asIdeal := by
    rw [← mem_source]
    intro h
    apply hp
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem b (Finset.mem_univ i)) h
  have hex : ∃ k, form 1 i (c k) ∉ (show PrimeSpectrum (chart i) from y).asIdeal := by
    by_contra! h
    apply hn
    rw [← ha]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (h k)
  obtain ⟨k,hk⟩ := hex
  refine le_iSup (fun k => linearOpen (c k)) k
    ((orderedFrame n m).patch_sub (coefficientsOnSource (c k)) i ?_)
  rw [patch_image]
  exact ⟨y,hk,rfl⟩

/-- Exactly d+1 affine charts suffice near a point whose fiber has dimension d. -/
theorem short_cover (p : PrimeSpectrum (R n m)) {d : ℕ}
    (hd : topologicalKrullDim ((pr₂ n m).fiber p) ≤ (d : WithBot ℕ∞)) :
    ∃ (b : R n m) (_ : b ∉ p.asIdeal)
      (V : Fin (d+1) → (Glued.ordered n m).Opens),
      pr₂ n m ⁻¹ᵁ PrimeSpectrum.basicOpen b ≤ iSup V ∧
      affineFaces (pr₂ n m ⁻¹ᵁ PrimeSpectrum.basicOpen b) V := by
  rw [dimension_fiber] at hd
  obtain ⟨c,b,a,hb,ha⟩ := Shrink.coefficients p.asIdeal 1 (d:=d)
    (fun i => (fiber_dim_all p.asIdeal {i}).trans hd)
  refine ⟨∏ i, b i, p.asIdeal.primeCompl.prod_mem (fun i _ => hb i),
    fun k => linearOpen (c k), covers c b a ha, ?_⟩
  rw [principal_preimage (pr₂ n m)]
  exact (orderedFrame n m).affine_principal (fun k => coefficientsOnSource (c k)) _

end IsoComm.V23.FiberBound
