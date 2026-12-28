import Proof.V23DirectRestriction
import Proof.V23PushforwardLocalization
import Proof.V19CxAffineRes
import Proof.V19CxNerveRlimNatural
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-! # Principal localization of Čech cochains and their cohomology -/
noncomputable section
namespace IsoComm.V19.Cech.Direct
open AlgebraicGeometry CategoryTheory HomologicalComplex Cx Nerve
open IsoComm.V23.Affine
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 70000

variable {X : Scheme.{0}} {R : Type} [CommRing R] {W V : X.Opens}
  {t : ℕ} (a : R →+* Γ(X, W)) (b : R →+* Γ(X, V)) (U : Fin t → X.Opens)
  (M : X.Modules) [M.IsQuasicoherent] (k : V ≤ W) (e : ∀ r, ringRes k (a r) = b r)
  (r : R) (he : V = X.basicOpen (a r))

include he in
lemma face_principal (D : Finset (Fin t)) :
    face V U D = X.basicOpen (faceRing a U D r) := by
  change face V U D = X.basicOpen (X.presheaf.map
    (homOfLE (show face W U D ≤ W from inf_le_left)).op (a r))
  rw [Scheme.basicOpen_res, face, face, inf_right_comm, inf_eq_right.mpr (X.basicOpen_le _), he]

def affineFaces (W : X.Opens) (U : Fin t → X.Opens) : Prop :=
  ∀ D : Finset (Fin t), D.Nonempty → IsAffineOpen (face W U D)

include he in
lemma affineFaces_principal (hf : affineFaces W U) : affineFaces V U := by
  intro D hD
  rw [face_principal a U r he D]
  exact (hf D hD).basicOpen _

include he in
lemma cubeRes_local (hf : affineFaces W U) (i : ℕ) :
    IsLocalizedModule.Away r ((cubeRes a b U M k e).degree (i+1)) := by
  have h (D : Cell t (i+1)) : IsLocalizedModule (.powers r)
      ((cubeRes a b U M k e).app D.val) :=
    res_local M (hf D.val (site D).property) (face_le U k D.val)
      (faceRing_res a b U k e D.val) r (face_principal a U r he D.val)
  exact IsLocalizedModule.pi (.powers r)
    (fun D : Cell t (i+1) => (cubeRes a b U M k e).app D.val)

include he in
theorem cech_local (hf : affineFaces W U) (i : ℕ) :
    IsLocalizedModule.Away r (homologyMap
      (mapDerived (sectionMap (cubeRes a b U M k e))) i).hom := by
  apply localization_homology (R := CommRingCat.of R) r
  intro j
  let u := cubeRes a b U M k e
  exact localization_square (R := CommRingCat.of R) r
    (f := ModuleCat.ofHom (u.degree (j+1)))
    (sectionEquiv (cube a U M) j).symm.toModuleIso
    (sectionEquiv (cube b U M) j).symm.toModuleIso
    (by
      apply (cancel_mono (sectionEquiv (cube b U M) j).toModuleIso.hom).mp
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change sectionEquiv (cube b U M) j ((sectionEquiv (cube b U M) j).symm (u.degree (j+1) x)) =
        u.degree _ (sectionEquiv (cube a U M) j ((sectionEquiv (cube a U M) j).symm x))
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
    (cubeRes_local a b U M k e r he hf j)

end IsoComm.V19.Cech.Direct
