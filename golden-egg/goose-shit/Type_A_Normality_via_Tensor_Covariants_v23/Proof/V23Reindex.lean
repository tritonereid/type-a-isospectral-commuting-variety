import Proof.V19DepthAll51
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! # Base change along a permutation of the two lists of points -/

noncomputable section
namespace IsoComm.V23.Reindex
open CategoryTheory CategoryTheory.Limits DerivedCategory
open V19 V19.Hyper
attribute [local instance] HasDerivedCategory.standard
universe u
variable {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B)

/-- View a B-module as an A-module along an isomorphism. -/
abbrev res := ModuleCat.restrictScalars.{0} e.toRingHom

abbrev change (L : Hyper.Complex B) : Hyper.Complex A :=
  ((res e).mapHomologicalComplex (ComplexShape.up ℕ)).obj L

lemma res_smul (N : ModuleCat.{0} B) (r : A) (x : N) :
    (r • (show (res e).obj N from x) : (res e).obj N) = e r • x := rfl

def move (p : PrimeSpectrum A) : PrimeSpectrum B :=
  PrimeSpectrum.comap e.symm.toRingHom p

lemma support (p : PrimeSpectrum A) (K : ModuleCat.{0} A) (N : ModuleCat.{0} B)
    (i : K ≅ (res e).obj N) (hp : p ∈ Module.support A K) :
    move e p ∈ Module.support B N := by
  rw [Module.mem_support_iff'] at hp ⊢
  obtain ⟨x,hx⟩ := hp
  refine ⟨i.hom x,fun b hb h => hx (e.symm b) hb ?_⟩
  apply i.toLinearEquiv.injective
  rw [map_zero,map_smul]
  change e (e.symm b) • (show N from i.hom x) = 0
  rwa [e.apply_symm_apply]

def cohomology (L : Hyper.Complex B) (i : ℕ) :
    Hyper.H (change e L) i ≅ (res e).obj (Hyper.H L i) :=
  Hyper.homologyIso _ _ ≪≫ (L.sc i).mapHomologyIso (res e) ≪≫
    (res e).mapIso (Hyper.homologyIso L i).symm

lemma regular (N : ModuleCat.{0} B) {rs : List B}
    (hr : RingTheory.Sequence.IsWeaklyRegular N rs) :
    RingTheory.Sequence.IsWeaklyRegular ((res e).obj N) (rs.map e.symm) := by
  apply Depth.regular_transport (S := A) (N := (res e).obj N)
    (show N ≃+ (res e).obj N from AddEquiv.refl N) e.symm _ hr
  intro b x
  change b • x = e (e.symm b) • x
  rw [e.apply_symm_apply]

lemma depth (p : PrimeSpectrum A) (N : ModuleCat.{0} B) (rs : List B)
    (hm : ∀ b ∈ rs, b ∈ (move e p).asIdeal)
    (hr : RingTheory.Sequence.IsWeaklyRegular N rs) :
    (rs.length : ℕ∞) ≤ p.asIdeal.depth ((res e).obj N) := by
  have hm' : ∀ a ∈ rs.map e.symm, a ∈ p.asIdeal := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hm b hb
  simpa only [List.length_map] using Acyclic.depth_of_regular p.asIdeal
    ((res e).obj N) _ hm' (regular e N hr)

end IsoComm.V23.Reindex
