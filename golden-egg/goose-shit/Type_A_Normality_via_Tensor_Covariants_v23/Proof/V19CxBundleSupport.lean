import Proof.V19CxBundleComplex
import Proof.V19DepthImage
import Proof.V19Lemma43

/-!
# Lower local-cohomology bounds for the tensor formula of Lemma 4.8
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct Interpolation
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ}


open Hyper CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard

theorem lower_pull {A : Type} [CommRing A] (P : Ideal A) [P.IsPrime]
    {X Y : Hyper.Complex A} (e : X ≅ Y) (I : Ideal (Localization.AtPrime P)) (d : ℕ)
    (h : LowerBound I d (image (stalk P Y))) : LowerBound I d (image (stalk P X)) := by
  let u : image (stalk P X) ≅ image (stalk P Y) :=
    (imageFunctor _).mapIso (((localize P.primeCompl).mapHomologicalComplex _).mapIso e)
  intro N hN a ha
  exact ⟨fun f g => (cancel_mono u.hom).mp ((h N hN a ha).elim _ _)⟩

/-- No incidence or codimension hypotheses are required for this bound. -/
theorem tensorLemma48 {α : Type*} [DecidableEq α] (s : Stratum n m α) (E : Bundle n m)
    (J : Finset (Fin n)) (P : Ideal (R n m)) [P.IsPrime] (a : ℤ) (ha : a < s.rank) :
    IsZero (localH (s.stalkIdeal P) a (image (stalk P (bundleComplex E J)))) :=
  (lower_pull P (bundleIso E J) _ _ (s.bundle_lower P E J)).vanish a ha

end IsoComm.V19.Hilb.External

