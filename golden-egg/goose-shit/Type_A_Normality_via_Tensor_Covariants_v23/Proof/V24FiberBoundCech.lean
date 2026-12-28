import Proof.V23PushforwardMain
import Proof.V23Stalk
import Proof.V23LocalSupportStalk
import Proof.V19DepthImageBounds

/-!
# A local finite-cover bound on higher direct images

For a map to an affine scheme and a quasi-coherent source module, a finite
affine cover computes the derived image. A second, possibly shorter cover
over a principal neighborhood suffices to bound the cohomology at a point.
-/

noncomputable section
namespace IsoComm.V23.FiberBound
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules DerivedCategory
open V19 V19.Cech V19.Cech.Direct V19.Hyper
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 115000
open PrimeSpectrum IsoComm.V23.Affine

variable {A : CommRingCat.{0}} {X : Scheme.{0}} (p : X ⟶ Spec A)
  {t : ℕ} (U : Fin t → X.Opens) {M : X.Modules} [M.IsQuasicoherent]
  (I : InjectiveResolution M)

lemma localized_zero (x : PrimeSpectrum A) (b : A) (hb : b ∉ x.asIdeal)
    (E N : ModuleCat.{0} A) (f : E ⟶ N) (hf : IsLocalizedModule.Away b f.hom)
    (hz : IsZero N) : Subsingleton (Affine.fiber x E) := by
  refine (Affine.toGerms x E).toEquiv.subsingleton_congr.mp ?_
  have : Subsingleton N := ModuleCat.isZero_iff_subsingleton.mp hz
  apply subsingleton_of_forall_eq 0
  intro z
  induction z using LocalizedModule.induction_on with
  | _ u s =>
    obtain ⟨⟨r, k, rfl⟩, hr⟩ :=
      (IsLocalizedModule.eq_zero_iff (Submonoid.powers b) f.hom (m := u)).mp (Subsingleton.elim _ _)
    rw [← LocalizedModule.zero_mk s]
    refine LocalizedModule.mk_eq.mpr
      ⟨⟨b ^ k, x.asIdeal.primeCompl.pow_mem hb k⟩, ?_⟩
    rw [smul_zero, smul_zero, smul_comm]
    exact (congrArg (fun w : E => s • w) hr).trans (smul_zero _)

omit [M.IsQuasicoherent] in
lemma cochains_zero (a : ℕ) (ha : t ≤ a) {W : X.Opens} (g : A →+* Γ(X,W)) :
    IsZero ((cochains g U M).homology a) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  apply HomologicalComplex.ExactAt.of_isZero
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact (Nerve.sectionEquiv (cube g U M) a).toEquiv.subsingleton_congr.mpr
    (subsingleton_above _ _ (by omega))

lemma over_open (Z : (Spec A).Opens) (hc : p ⁻¹ᵁ Z ≤ iSup U)
    (hf : affineFaces (p ⁻¹ᵁ Z) U) (a : ℕ) (ha : t ≤ a) :
    IsZero ((sectionsAt (imageComplex p I) Z).homology a) := by
  let e := compareH (coeff p Z) U I hc hf a ≪≫
    (HomologicalComplex.homologyFunctor _ _ a).mapIso (pushSectionsComplex p Z I.cocomplex)
  exact (cochains_zero (A:=A) (M:=M) U a ha (coeff p Z)).of_iso e.symm

/-- Higher direct image at a point of an affine target. -/
abbrev stalkH (x : PrimeSpectrum A) (M : X.Modules) (a : ℕ) :=
  (Support.linearStalk (X:=Spec A) x).obj
    ((homologyFunctor _ (a : ℤ)).obj (Affine.push p M))

include I in
lemma stalk_bound (x : PrimeSpectrum A)
    (hc : (⊤ : X.Opens) ≤ iSup U) (hf : affineFaces ⊤ U)
    (b : A) (hb : b ∉ x.asIdeal) {r : ℕ} (V : Fin r → X.Opens)
    (hc' : p ⁻¹ᵁ basicOpen b ≤ iSup V) (hf' : affineFaces (p ⁻¹ᵁ basicOpen b) V)
    (a : ℕ) (ha : r ≤ a) : IsZero (stalkH p x M a) := by
  let K := imageComplex p I
  have hl : Localizing K := localizing_image p U I hc hf
  let E := globalComplex K
  let e := (homologyFunctor _ (a : ℤ)).mapIso (imageIso p I hl).symm ≪≫
    (Affine.derivedH (tilde.functor A) (a : ℤ)).app (image E) ≪≫
    (tilde.functor A).mapIso (Hyper.homologyIso E a)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply ((Affine.atPrime x).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr
  exact localized_zero x b hb (E.homology a) _ _ (hl b a)
    (over_open p V I (basicOpen b) hc' hf' a ha)

end IsoComm.V23.FiberBound
