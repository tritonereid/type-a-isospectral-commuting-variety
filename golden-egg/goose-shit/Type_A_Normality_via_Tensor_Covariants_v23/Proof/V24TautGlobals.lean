import Proof.V24TautSection
import Proof.V24TautKernel

/-!
# The actual global-section map from the reduced polygraph

For every ambient polynomial, its value on a chart is its ordinary
pullback modulo the incidence ideals. This determines the section
uniquely. The result is linear over the full ambient ring.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 24000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}
open AlgebraicGeometry CategoryTheory TensorProduct V19.Hilb.Glued V19.Hilb.Geometric
  V19.Hilb.Smooth V19.Hilb.Affine.Descent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


open V19.Cech.Direct

set_option Elab.async false
abbrev globalModule (n : ℕ) (D : Finset (Fin m)) :=
  space (orderedFamily n D) (coeff (projection n m) ⊤)

def readOrderedGlobal (n : ℕ) (D : Finset (Fin m)) :
    globalModule n D ≃ₗ[R n m] LinearMap.ker ((openCube n D).d 1) :=
  readGlobal (coeff (projection n m) ⊤) (uAtlas m n).opens
    (uAtlas m n).covering (orderedFamily n D)

def polynomialPull (n : ℕ) (D : Finset (Fin m)) :
    PolyFace n D ≃ₗ[R n m] globalModule n D :=
  openKernel n D ≪≫ₗ (readOrderedGlobal n D).symm

lemma point_nonempty {t : ℕ} (P : Cell t 1) : P.val.Nonempty := Faces.NE P

lemma Faces.ker_apply {A : Type} [CommRing A] {t : ℕ} {X Y : Cube A t}
    (e : Faces X Y)
    (h : ∀ S hS (r : A) x, e.app S hS (r • x) = r • e.app S hS x)
    (x : LinearMap.ker (X.d 1)) (P : Cell t 1) :
    (e.ker h x).val P = e.app P.val (point_nonempty P) (x.val P) := rfl

lemma fromCharts_app (hS : S.Nonempty) (x : Mark S D) :
    (fromCharts n D).app S hS x = faceRead hS D x := rfl

lemma kernelEquiv_face (x : PolyFace n D) (P : Cell (count m n) 1) :
    (kernelEquiv n D x).val P = graphPull P.val D x := rfl

lemma openKernel_eq (x : PolyFace n D) (P : Cell (count m n) 1) :
    (openKernel n D x).val P = (fromCharts n D).app P.val (point_nonempty P)
      ((kernelEquiv n D x).val P) :=
  Faces.ker_apply (fromCharts n D) (fun _ hS r v => map_smul (chartFace hS D) r v)
    (kernelEquiv n D x) P

lemma openKernel_value (x : PolyFace n D) (P : Cell (count m n) 1) :
    (openKernel n D x).val P = faceRead (point_nonempty P) D (graphPull P.val D x) := by
  have e := openKernel_eq x P
  rw [kernelEquiv_face] at e
  exact e.trans (fromCharts_app (point_nonempty P) (graphPull P.val D x))

lemma polynomialPull_read (x : PolyFace n D) :
    readOrderedGlobal n D (polynomialPull n D x) = openKernel n D x :=
  (readOrderedGlobal n D).apply_symm_apply (openKernel n D x)

lemma atVertex (x : PolyFace n D) (k : Fin (count m n)) :
    raw (orderedFamily n D) (show face ⊤ (uAtlas m n).opens (vertex k).val ≤ ⊤ from le_top)
      (polynomialPull n D x) =
        faceRead (point_nonempty (vertex k)) D (graphPull (vertex k).val D x) := by
  have h := polynomialPull_read x
  exact (readGlobal_apply (coeff (projection n m) ⊤) (uAtlas m n).opens
    (uAtlas m n).covering (M := orderedFamily n D) (polynomialPull n D x) k).symm.trans
      ((congrFun (congrArg Subtype.val h) (vertex k)).trans (openKernel_value x (vertex k)))

lemma atFace (hS : S.Nonempty) (x : PolyFace n D) :
    raw (orderedFamily n D) (show face ⊤ (uAtlas m n).opens S ≤ ⊤ from le_top)
      (polynomialPull n D x) = faceRead hS D (graphPull S D x) := by
  obtain ⟨k,hk⟩ := hS
  let h : (vertex k).val ⊆ S := Finset.singleton_subset_iff.mpr hk
  let z := (atVertex x k)
  have t := faceRead_natural h (point_nonempty (vertex k)) ⟨k,hk⟩ D (graphPull (vertex k).val D x)
  rw [graphPull_restrictS] at t
  exact (raw_raw (orderedFamily n D) (show face ⊤ (uAtlas m n).opens (vertex k).val ≤ ⊤
    from le_top) (face_mono (uAtlas m n).opens h) _).symm.trans
      ((congrArg (raw (orderedFamily n D) (face_mono (W := ⊤) (uAtlas m n).opens h)) z).trans t)

theorem polynomialPull_value (hS : S.Nonempty) (p : R n m) (D : Finset (Fin m)) :
    raw (orderedFamily n D) (show orderedMap S hS ''ᵁ ⊤ ≤ ⊤ from le_top)
      (polynomialPull n D (polyPack n D p)) =
        orderedRead hS D (Ideal.Quotient.mk (incidence S D) (inc S (exchange n m p))) := by
  let h := (uAtlas m n).face_chart S hS
  have e := atFace hS (polyPack n D p)
  apply (raw_injective (orderedFamily n D) h)
  exact (raw_raw (orderedFamily n D) _ _ _).trans e

theorem polynomialPull_natural (h : D ⊆ E) (x : PolyFace n D) :
    (orderedFamilyMap n h).app ⊤ (polynomialPull n D x) =
      polynomialPull n E (polyMap n h x) := by
  apply local_eq (M := orderedFamily n E) _ (fun i => inf_le_left)
    (vertex_cover (uAtlas m n).opens (uAtlas m n).covering)
  intro i
  rw [raw_hom,atVertex,atVertex,← graphPull_restrictD]
  exact (faceRead_map (point_nonempty (vertex i)) h (graphPull (vertex i).val D x)).symm

end IsoComm.V23.Taut
