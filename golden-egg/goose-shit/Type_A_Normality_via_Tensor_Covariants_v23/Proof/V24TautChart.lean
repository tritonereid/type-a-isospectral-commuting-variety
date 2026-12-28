import Proof.V24TautFamily
import Proof.V24TautMark
import Proof.V23AtlasOrdered

/-!
# Chart sections of the geometric pullback

Each representative u is the section u tensor 1. This formula proves
compatibility both with open restrictions and with marking further points.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 300000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}
open AlgebraicGeometry CategoryTheory TensorProduct V19.Hilb.Glued V19.Hilb.Geometric
  V19.Hilb.Smooth V19.Hilb.Affine.Descent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open V19.Cech.Direct

lemma orderedRead_mk (hS : S.Nonempty) (D : Finset (Fin m)) (u : U S) :
    orderedRead hS D (Ideal.Quotient.mk (incidence S D) u) =
      readOrdered (diagram n D) hS (u ⊗ₜ[A S] (1 : BaseFamily S D)) := by
  rw [orderedRead,LinearEquiv.trans_apply,Q.baseChange_mk]
  rfl

lemma orderedRead_step (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty)
    (D : Finset (Fin m)) (u : U S) :
    letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (ordered_mono h)).toRingHom)) :=
      Hilb.Affine.Diagram.openInclusion (uAtlas m n) h hS
    Hilb.Affine.openStep (orderedFamily n D) (orderedMap_comp h hS hT)
      (orderedRead hS D (Ideal.Quotient.mk (incidence S D) u)) =
      orderedRead hT D (Ideal.Quotient.mk (incidence T D) (incU h u)) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (ordered_mono h)).toRingHom)) :=
    Hilb.Affine.Diagram.openInclusion (uAtlas m n) h hS
  rw [orderedRead_mk,orderedRead_mk,readOrdered_step (diagram n D) h hS hT]
  rfl

lemma orderedRead_map (hS : S.Nonempty) (h : D ⊆ E) (u : U S) :
    (orderedFamilyMap n h).app (orderedMap S hS ''ᵁ ⊤)
      (orderedRead hS D (Ideal.Quotient.mk (incidence S D) u)) =
      orderedRead hS E (Ideal.Quotient.mk (incidence S E) u) := by
  rw [orderedRead_mk,orderedRead_mk]
  exact readOrdered_map_tmul (diagramMap n h) hS u (1 : BaseFamily S D)

/-- The affine target uses the paper's polygraph order of coordinates. -/
abbrev targetRing (n m : ℕ) : CommRingCat.{0} := .of (R n m)

def projection (n m : ℕ) : Glued.ordered m n ⟶ Spec (targetRing n m) :=
  pr₂ m n ≫ Spec.map (CommRingCat.ofHom (switch n m).toRingHom)

lemma projection_chart (hS : S.Nonempty) :
    orderedMap S hS ≫ projection n m = Spec.map (CommRingCat.ofHom (chartHom S)) := by
  rw [projection,← Category.assoc,orderedMap_pr₂,← Spec.map_comp]
  rfl

def chartRead (hS : S.Nonempty) (D : Finset (Fin m)) :
    Mark S D ≃ₗ[R n m] chartSections (orderedMap S hS)
      (CommRingCat.ofHom (chartHom S)) (orderedFamily n D) :=
  ((ModuleCat.restrictScalars (chartHom S)).mapIso (orderedRead hS D).toModuleIso).toLinearEquiv

def faceRead (hS : S.Nonempty) (D : Finset (Fin m)) :
    Mark S D ≃ₗ[R n m] (cube (coeff (projection n m) ⊤)
      (uAtlas m n).opens (orderedFamily n D)).obj S :=
  (chartRead hS D).trans (readChart _ ((uAtlas m n).face_chart S hS) (projection_chart hS))

lemma faceRead_natural (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty)
    (D : Finset (Fin m)) (x : Mark S D) :
    (cube (coeff (projection n m) ⊤) (uAtlas m n).opens (orderedFamily n D)).map h
      (faceRead hS D x) = faceRead hT D (restrictS h D x) := by
  obtain ⟨u,rfl⟩ := mk_surj S D x
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (ordered_mono h)).toRingHom)) :=
    Hilb.Affine.Diagram.openInclusion (uAtlas m n) h hS
  let M := orderedFamily n D
  let a := ((uAtlas m n).face_chart S hS).le
  let b := ((uAtlas m n).face_chart T hT).le
  let v := orderedRead hS D (Ideal.Quotient.mk (incidence S D) u)
  change raw M (face_mono (uAtlas m n).opens h) (raw M a v) =
    raw M b (orderedRead hT D (Ideal.Quotient.mk (incidence T D) (incU h u)))
  rw [← orderedRead_step h hS hT, Hilb.Affine.openStep_apply, Hilb.Affine.along,raw_raw]
  exact (raw_raw M _ _ _).symm

lemma faceRead_map (hS : S.Nonempty) (h : D ⊆ E) (x : Mark S D) :
    faceRead hS E (restrictD S h x) =
      (toCube (coeff (projection n m) ⊤) (uAtlas m n).opens (orderedFamilyMap n h)).app S
        (faceRead hS D x) := by
  obtain ⟨u,rfl⟩ := mk_surj S D x
  let k := ((uAtlas m n).face_chart S hS).le
  exact (congrArg (raw (orderedFamily n E) k) (orderedRead_map hS h u).symm).trans
    (raw_hom (orderedFamilyMap n h) k _)

end IsoComm.V23.Taut
