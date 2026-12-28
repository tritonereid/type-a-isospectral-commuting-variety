import Proof.V19DepthImageH
import Proof.V19CovEdge

/-!
# Detect support of derived cohomology from localized cycles

Work with a genuine chain map on a nonnegative complex. When its
localization sends cycles to boundaries, the range of its derived
cohomology map has no support at the given prime.
-/

noncomputable section
namespace IsoComm.V19.Edge
open CategoryTheory HomologicalComplex Hyper
attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] {K : Hyper.Complex R}

lemma clear_boundary {M L : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup L] [Module R L] {S : Submonoid R} (d : L →ₗ[R] M) (x : M)
    (h : ∃ y, LocalizedModule.map S d y = LocalizedModule.mk x 1) :
    ∃ (s : S) (z : L), s.val • x = d z := by
  obtain ⟨y,hy⟩ := h
  induction y using LocalizedModule.induction_on with
  | _ z t =>
    rw [LocalizedModule.map_mk,LocalizedModule.mk_eq] at hy
    obtain ⟨u,hu⟩ := hy
    refine ⟨u * t, u.val • z, ?_⟩
    rw [Submonoid.coe_mul,mul_smul,map_smul]
    simpa only [one_smul,Submonoid.smul_def] using hu.symm

def bounds (K : Hyper.Complex R) (S : Submonoid R) (i : ℕ)
    (u : K.X (i+1) ⟶ K.X (i+1)) : Prop :=
  ∀ x : LocalizedModule S (K.X (i+1)), LocalizedModule.map S (K.d (i+1) (i+2)).hom x = 0 →
    ∃ y, LocalizedModule.map S (K.d i (i+1)).hom y = LocalizedModule.map S u.hom x

lemma homology_kill (f : K ⟶ K) (S : Submonoid R) (i : ℕ) (h : bounds K S i (f.f (i+1)))
    (x : K.homology (i+1)) : ∃ s : S, s.val • (homologyMap f (i+1)).hom x = 0 := by
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ (i+1))).mp inferInstance x
  have hz : (K.d (i+1) (i+2)).hom ((K.iCycles (i+1)).hom z) = 0 :=
    ConcreteCategory.congr_hom (K.iCycles_d _ _) z
  have hb := h (LocalizedModule.mk ((K.iCycles (i+1)).hom z) 1)
    (by rw [LocalizedModule.map_mk,hz,LocalizedModule.zero_mk])
  rw [LocalizedModule.map_mk] at hb
  obtain ⟨s,w,hs⟩ := clear_boundary _ _ hb
  refine ⟨s,?_⟩
  have he : s.val • (cyclesMap f (i+1)).hom z = (K.toCycles i (i+1)).hom w := by
    apply (ModuleCat.mono_iff_injective (K.iCycles (i+1))).mp inferInstance
    rw [map_smul]
    exact (congrArg (s.val • ·) (ConcreteCategory.congr_hom (cyclesMap_i f _) z)).trans
      (hs.trans (ConcreteCategory.congr_hom (K.toCycles_i _ _) w).symm)
  change s.val • (K.homologyπ _ ≫ homologyMap f _).hom z = 0
  rw [homologyπ_naturality,ModuleCat.hom_comp,LinearMap.comp_apply,← map_smul,he]
  exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ _ _) w

lemma Hmap_kill (f : K ⟶ K) (S : Submonoid R) (i : ℕ) (h : bounds K S i (f.f (i+1)))
    (x : Hyper.H K (i+1)) : ∃ s : S, s.val • (Hmap f (i+1)).hom x = 0 := by
  let u := homologyIso K (i+1)
  obtain ⟨s,hs⟩ := homology_kill f S i h (u.hom.hom x)
  refine ⟨s,?_⟩
  apply (ModuleCat.mono_iff_injective u.hom).mp inferInstance
  rw [map_zero,map_smul]
  exact (congrArg (s.val • ·)
    (ConcreteCategory.congr_hom (homologyIso_natural f (i+1)) x)).trans hs

lemma range_avoid (f : K ⟶ K) (p : PrimeSpectrum R) (i : ℕ)
    (h : bounds K p.asIdeal.primeCompl i (f.f (i+1))) :
    p ∉ Module.support R (LinearMap.range (Hmap f (i+1)).hom) := by
  intro hp
  obtain ⟨⟨x,y,rfl⟩,hx⟩ := Module.mem_support_iff'.mp hp
  obtain ⟨s,hs⟩ := Hmap_kill f _ i h y
  exact hx s.val s.property (Subtype.ext hs)

lemma H_avoid (p : PrimeSpectrum R) (i : ℕ)
    (h : bounds K p.asIdeal.primeCompl i (𝟙 _)) :
    p ∉ Module.support R (Hyper.H K (i+1)) := by
  intro hp
  obtain ⟨x,hx⟩ := Module.mem_support_iff'.mp hp
  obtain ⟨s,hs⟩ := Hmap_kill (𝟙 K) _ i h x
  rw [Hmap,imageMap_id,CategoryTheory.Functor.map_id] at hs
  exact hx s.val s.property hs

end IsoComm.V19.Edge
