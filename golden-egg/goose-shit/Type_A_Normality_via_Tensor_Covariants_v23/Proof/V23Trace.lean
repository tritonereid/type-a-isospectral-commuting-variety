import Proof.V19DepthProposition51

/-! # Averaging after localization on derived cohomology -/

noncomputable section
namespace IsoComm.V23
open V19 V19.Cx V19.Hilb V19.Hyper CategoryTheory DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
variable {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M]
  {n m : ℕ}

lemma map_zero_of_avoid (f : Module.End A M) (p : PrimeSpectrum A)
    (h : p ∉ Module.support A (LinearMap.range f)) :
    LocalizedModule.map p.asIdeal.primeCompl f = 0 := by
  have := Module.notMem_support_iff.mp h
  let i := (LinearMap.range f).subtype
  have he : f = i.comp f.rangeRestrict := rfl
  have eq : LocalizedModule.map p.asIdeal.primeCompl f =
      (LocalizedModule.map p.asIdeal.primeCompl i).comp
        (LocalizedModule.map p.asIdeal.primeCompl f.rangeRestrict) := by
    rw [Depth.localize_comp]
    rfl
  rw [eq]
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,Subsingleton.elim (LocalizedModule.map _ f.rangeRestrict x) 0,map_zero]
  rfl

abbrev StalkH (K : Hyper.Complex A) (p : PrimeSpectrum A) (a : ℕ) :=
  LocalizedModule p.asIdeal.primeCompl (H K a)

abbrev stalkAction {K : Hyper.Complex A} (p : PrimeSpectrum A) (a : ℕ) (u : K ⟶ K) :=
  LocalizedModule.map p.asIdeal.primeCompl (Hmap u a).hom

lemma average {K : Hyper.Complex (R n m)} (p : PrimeSpectrum (R n m))
    (a : ℕ) (u : Orderings m → (K ⟶ K))
    (h : p ∉ Module.support (R n m) (LinearMap.range (Hmap (∑ τ, u τ) a).hom))
    (x : StalkH K p a) (hx : ∀ τ, stalkAction p a (u τ) x = x) : x = 0 := by
  have hz := DFunLike.congr_fun (map_zero_of_avoid _ _ h) x
  have he : (Hmap (∑ τ, u τ) a).hom = ∑ τ, (Hmap (u τ) a).hom := by
    rw [Hmap,imageMap_sum,CategoryTheory.Functor.map_sum,ModuleCat.hom_sum]
  rw [he,map_sum,LinearMap.sum_apply,LinearMap.zero_apply] at hz
  change ∑ τ, stalkAction p a (u τ) x = 0 at hz
  simp only [hx,Finset.sum_const,Finset.card_univ] at hz
  rw [← Nat.cast_smul_eq_nsmul (R n m)] at hz
  have hh := congrArg ((weigh n m) • ·) hz
  rwa [smul_smul,weigh_mul,one_smul,smul_zero] at hh

end IsoComm.V23
