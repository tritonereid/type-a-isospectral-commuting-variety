import Proof.V24DepthInputProducts
import Proof.V24DepthInputResolution
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localizing the tensor product with an auxiliary bundle

These calculations separate the projective coefficient module, the
extension of scalars along the first projection, and the ideal factor.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
open TensorProduct V19.Hilb

abbrev localized (P : Ideal R) [P.IsPrime] (M : ModuleCat.{0} R) :=
  ModuleCat.of (Localization.AtPrime P) (LocalizedModule.AtPrime P M)

lemma equivalent_bound {M N : ModuleCat.{0} R} (e : M ≃ₗ[R] N)
    (h : HasProjectiveDimensionLE M d) : HasProjectiveDimensionLE N d :=
  hasProjectiveDimensionLE_of_linearEquiv e d

variable (P : Ideal R) [P.IsPrime]

def local_equiv {M N : ModuleCat.{0} R} (e : M ≃ₗ[R] N) :
    localized P M ≃ₗ[Localization.AtPrime P] localized P N :=
  (LocalizedModule.equivTensorProduct P.primeCompl M).trans
    ((e.baseChange R (Localization.AtPrime P) M N).trans
      (LocalizedModule.equivTensorProduct P.primeCompl N).symm)

def local_tensor (M : ModuleCat.{0} R) (I : Ideal R) :
    localized P (tens M (ModuleCat.of R I)) ≃ₗ[Localization.AtPrime P]
      (Localization.AtPrime P ⊗[R] M) ⊗[Localization.AtPrime P] atPoint P I :=
  (LocalizedModule.equivTensorProduct P.primeCompl _).trans
    ((AlgebraTensorModule.distribBaseChange R (Localization.AtPrime P) M I).trans
      (TensorProduct.congr (LinearEquiv.refl _ _) (External.pull (Localization.AtPrime P) I)))

theorem local_tensor_bound (M : ModuleCat.{0} R) [Module.Projective R M] (I : Ideal R)
    (h : HasProjectiveDimensionLE (ModuleCat.of (Localization.AtPrime P) (atPoint P I)) d) :
    HasProjectiveDimensionLE (localized P (tens M (ModuleCat.of R I))) d := by
  let F := ModuleCat.of (Localization.AtPrime P) (Localization.AtPrime P ⊗[R] M)
  let J := ModuleCat.of (Localization.AtPrime P) (atPoint P I)
  exact equivalent_bound (M:=tens F J) (local_tensor P M I).symm (tensor_projective F J h)

variable {A : Type} [CommRing A] [Algebra A R]

def pull_tensor (E N : ModuleCat.{0} A) (I : Ideal R) (e : R ⊗[A] N ≃ₗ[R] I) :
    R ⊗[A] (E ⊗[A] N) ≃ₗ[R] (R ⊗[A] E) ⊗[R] I :=
  (AlgebraTensorModule.distribBaseChange A R E N).trans
    (TensorProduct.congr (LinearEquiv.refl _ _) e)

theorem pull_tensor_bound (E N : ModuleCat.{0} A) [Module.Projective A E]
    (I : Ideal R) (e : R ⊗[A] N ≃ₗ[R] I)
    (h : HasProjectiveDimensionLE (ModuleCat.of (Localization.AtPrime P) (atPoint P I)) d) :
    HasProjectiveDimensionLE (localized P (ModuleCat.of R (R ⊗[A] (E ⊗[A] N)))) d := by
  let M := ModuleCat.of R (R ⊗[A] E)
  let J := ModuleCat.of R I
  have he := local_equiv P (M:=ModuleCat.of R (R ⊗[A] (E ⊗[A] N))) (N:=tens M J)
    (pull_tensor E N I e)
  exact equivalent_bound he.symm (local_tensor_bound P M I h)

end IsoComm.V23.DepthInput
