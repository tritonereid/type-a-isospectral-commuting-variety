import Proof.V19CxSections
import Proof.V19CxMaps
import Proof.V19CxFlabbyCube

/-! The signed cube of sections on intersections of a finite family of opens. -/

noncomputable section

namespace IsoComm.V19.Cech.Direct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

variable {X : Scheme.{0}} {t d : ℕ}

open Cx

variable {R : Type} [CommRing R] {W V : X.Opens} (a : R →+* Γ(X, W))
  (U : Fin t → X.Opens) (M : X.Modules)

/-- Intersection inside the ambient open. -/
abbrev face (W : X.Opens) (U : Fin t → X.Opens) (D : Finset (Fin t)) :=
  W ⊓ D.inf U

lemma face_insert (D : Finset (Fin t)) (i : Fin t) :
    face W U (insert i D) = U i ⊓ face W U D := by
  rw [face,face,Finset.inf_insert,inf_left_comm]

lemma face_empty : face W U ∅ = W := by simp [face]

lemma face_mono {D E : Finset (Fin t)} (h : D ⊆ E) :
    face W U E ≤ face W U D :=
  inf_le_inf_left _ (Finset.le_inf fun _ hi => Finset.inf_le (h hi))

abbrev faceRing (D : Finset (Fin t)) : R →+* Γ(X, face W U D) :=
  (ringRes inf_le_left).comp a

def cube : Cube R t where
  obj D := space M (faceRing a U D)
  map {D E} h := res M (face_mono U h)
    (fun r => ringRes_ringRes (V:=face W U D) (W:=face W U E) _ _ (a r))
  refl _ := raw_self M _
  trans _ _ _ := raw_raw M _ _ _

lemma cube_map {D E : Finset (Fin t)} (h : D ⊆ E) (x : (cube a U M).obj D) :
    (cube a U M).map h x = raw M (face_mono U h) x := rfl

variable {M N : X.Modules}

def act (φ : M ⟶ N) {V : X.Opens} (b : R →+* Γ(X, V)) :
    space M b →ₗ[R] space N b where
  toFun x := φ.app V x
  map_add' x y := map_add (φ.app V).hom (x : Γ(M, V)) (y : Γ(M, V))
  map_smul' r x := Scheme.Modules.Hom.app_smul φ (b r) x

lemma raw_hom (φ : M ⟶ N) (k : V ≤ W) (x : Γ(M, W)) :
    raw N k (φ.app W x) = φ.app V (raw M k x) := by
  exact congr($((φ.mapPresheaf.naturality (homOfLE k).op).symm).hom x)

def toCube (φ : M ⟶ N) : (cube a U M).Hom (cube a U N) where
  app D := act φ (faceRing a U D)
  natural _ _ := raw_hom φ _ _

end IsoComm.V19.Cech.Direct

