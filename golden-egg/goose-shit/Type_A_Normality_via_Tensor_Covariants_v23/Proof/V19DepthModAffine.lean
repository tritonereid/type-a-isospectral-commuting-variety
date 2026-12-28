import Proof.V19DepthModLocal

/-! # Affine sections of finite locally free sheaves are finite projective -/

noncomputable section
namespace IsoComm.V19.Hilb.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {R S T : CommRingCat.{0}} {X Y : Scheme.{0}}

open SheafOfModules TopologicalSpace

lemma cover_mem {M : X.Modules} (σ : LocalGeneratorsData.{0} M) (x : X) :
    ∃ i, x ∈ σ.X i := by
  have hc := σ.coversTop
  rw [Opens.coversTop_iff,IsOpenCover] at hc
  rw [← Opens.mem_iSup,hc]
  trivial

lemma subchart (a : Spec R ⟶ X) (p : PrimeSpectrum R) (U : X.Opens) (hp : a p ∈ U) :
    ∃ r ∉ p.asIdeal, Set.range (principal a r) ⊆ U := by
  have hU : IsOpen (a ⁻¹' U : Set (PrimeSpectrum R)) := U.isOpen.preimage a.continuous
  obtain ⟨_,⟨r,rfl⟩,hpr,hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hU
  refine ⟨r,hpr,?_⟩
  rintro _ ⟨y,rfl⟩
  apply hsub
  exact (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).le
    (Set.mem_range_self y)

variable (M : X.Modules) [hfree : M.IsLocallyFree] [hfin : M.IsFiniteType]
  (a : Spec R ⟶ X) [IsOpenImmersion a]

/-- No global triviality or Noetherian hypothesis is used. -/
theorem affine_projective :
    Module.Finite R (Sec a M) ∧ Module.Projective R (Sec a M) := by
  apply finite_projective
  intro p
  obtain ⟨q,hq⟩ := hfree.exists_isLocallyFreeData
  obtain ⟨s,hs⟩ := hfin.exists_localGeneratorsData
  obtain ⟨i,hi⟩ := cover_mem q (a p)
  obtain ⟨j,hj⟩ := cover_mem s (a p)
  obtain ⟨r,hr,h⟩ := subchart a p (q.X i ⊓ s.X j) ⟨hi,hj⟩
  have := hs.isFiniteType j
  have hf := Generators.free (q.generators i) (a:=principal a r) (fun _ hx => (h hx).1)
  have ht := Generators.finite (s.generators j) (a:=principal a r) (fun _ hx => (h hx).2)
  exact ⟨r,hr,finiteFree M a r⟩

end IsoComm.V19.Hilb.Affine
