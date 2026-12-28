import Proof.V19CxTensorCompare
import Proof.V23Upper

/-!
# Upper vanishing on the derived stalks of the exterior tensor complex
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct Interpolation
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ}


open Cx Cech CategoryTheory DerivedCategory Hyper Compare
open IsoComm.V23
attribute [local instance] HasDerivedCategory.standard

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {t : ℕ}
  {X : Cover A M t} (Y : Model X)

def Model.stalkIso (p : PrimeSpectrum A) (a : ℕ) :
    StalkH Y.complex p a ≃ₗ[Localization.AtPrime p.asIdeal] StalkH X.complex p a :=
  ((Hyper.localize p.asIdeal.primeCompl).mapIso
    ((homologyFunctor _ (a : ℤ)).mapIso Y.derived)).toLinearEquiv

theorem Model.stalk_natural (p : PrimeSpectrum A) (a : ℕ)
    (u : X.cube.Hom X.cube) (x : StalkH Y.complex p a) :
    Y.stalkIso p a (stalkAction p a (Y.chainEnd u) x) =
      stalkAction p a (cochainMap u) (Y.stalkIso p a x) := by
  let F := homologyFunctor (ModuleCat.{0} A) (a : ℤ) ⋙ Hyper.localize p.asIdeal.primeCompl
  have h : F.map (imageMap (Y.chainEnd u)) ≫ F.map Y.derived.hom =
      F.map Y.derived.hom ≫ F.map (imageMap (cochainMap u)) := by
    rw [← Functor.map_comp,← Functor.map_comp,Y.derived_natural]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x

theorem tensorLemma47 (p : PrimeSpectrum (R n m)) (hr : 2 ≤ (PrimeStratum p.asIdeal).rank) :
    (∀ a, (PrimeStratum p.asIdeal).rank ≤ a →
      Subsingleton (StalkH (model5 n m).complex p a)) ∧
    (∀ a, (PrimeStratum p.asIdeal).rank - 1 ≤ a →
      Subsingleton (fixedStalk (model5 n m).complex
        (fun τ => (model5 n m).chainEnd (inputS Finset.univ τ)) p a)) ∧
    (∀ a, (PrimeStratum p.asIdeal).rank - 1 ≤ a →
      Subsingleton (fixedStalk (C n m) (fun τ => (permute n τ).map) p a)) := by
  obtain ⟨h,g,f⟩ := lemma47 p hr
  refine ⟨fun a ha => ((model5 n m).stalkIso p a).toEquiv.subsingleton_congr.mpr (h a ha),
    fun a ha => ?_,f⟩
  let e := (model5 n m).stalkIso p a
  let Z := fixedStalk (model5 n m).complex
    (fun τ => (model5 n m).chainEnd (inputS Finset.univ τ)) p a
  have H (x : Z) : e x.val ∈ fixedStalk (T n m)
      (fun τ => cochainMap (inputS Finset.univ τ)) p a := by
    intro τ
    exact ((model5 n m).stalk_natural p a (inputS Finset.univ τ) x.val).symm.trans
      (congrArg e (x.property τ))
  exact ⟨fun x y => Subtype.ext (e.injective (congrArg Subtype.val
    ((g a ha).elim ⟨_,H x⟩ ⟨_,H y⟩)))⟩

end IsoComm.V19.Hilb.External

