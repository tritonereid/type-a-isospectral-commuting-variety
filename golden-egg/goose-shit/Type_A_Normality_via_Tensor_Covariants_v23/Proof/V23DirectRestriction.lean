import Proof.V23PushforwardBase

/-! # Restricting an affine cover to a smaller ambient open -/

noncomputable section
namespace IsoComm.V19.Cech.Direct
open AlgebraicGeometry CategoryTheory

variable {X : Scheme.{0}} {R : Type} [CommRing R] {W V : X.Opens}
  {t : ℕ} (a : R →+* Γ(X, W)) (b : R →+* Γ(X, V)) (U : Fin t → X.Opens)
  (M : X.Modules) (k : V ≤ W) (e : ∀ r, ringRes k (a r) = b r)

lemma face_le (k : V ≤ W) (D : Finset (Fin t)) : face V U D ≤ face W U D :=
  inf_le_inf_right _ k

include e in
lemma faceRing_res (D : Finset (Fin t)) (r : R) :
    ringRes (face_le U k D) (faceRing a U D r) = faceRing b U D r := by
  change ringRes (face_le U k D) (ringRes inf_le_left (a r)) =
    ringRes (show face V U D ≤ V from inf_le_left) (b r)
  rw [← e, ringRes_ringRes, ringRes_ringRes]

def cubeRes (k : V ≤ W) (e : ∀ r, ringRes k (a r) = b r) :
    (cube a U M).Hom (cube b U M) where
  app D := res M (face_le U k D) (faceRing_res a b U k e D)
  natural {D E} h x := (raw_raw M (face_le U k D) (face_mono U h) x).trans
    (raw_raw M (face_mono U h) (face_le U k E) x).symm

end IsoComm.V19.Cech.Direct
