import Proof.V23SheafTest
import Proof.V23LocalizeHom

/-! # A canonical quasi-isomorphism from the associated complex of global sections -/

noncomputable section
namespace IsoComm.V23.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PrimeSpectrum Opposite
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 70000
variable {R : CommRingCat.{0}} {U V : (Spec R).Opens}


open HomologicalComplex

lemma basic_counit (K : FComplex R) (r : R) :
    toBasic r (globalComplex K) ≫
      ((sec (R := R) (basicOpen r)).mapHomologicalComplex _).map (counit K) =
        restriction K (show basicOpen r ≤ (⊤ : (Spec R).Opens) from le_top) := by
  ext i : 1
  exact Scheme.Modules.toOpen_fromTildeΓ_app (K.X i) (basicOpen r)

theorem quasiIso_counit (K : FComplex R) (h : Localizing K) : QuasiIso (counit K) := by
  apply sheaf_test
  intro r
  constructor
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ModuleCat.isIso_of_isLocalizedModule_comp (loc_cohomology r (globalComplex K) i) ?_
  rw [← homologyMap_comp, basic_counit]
  exact h r i

end IsoComm.V23.Affine
