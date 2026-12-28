import Proof.V24TautDerived
import Proof.V24TautNerve
import Proof.V24TautChart
import Proof.V23GeometricTransform

/-!
# The marked chart complex computes the sheaf Čech complex

The diagram isomorphism uses every nonempty intersection of the
ordered atlas. Its naturality compares the quotient map of ordered
coordinate rings with the pullback of the actual morphism of sheaves.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 28000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}
open AlgebraicGeometry CategoryTheory TensorProduct V19.Hilb.Glued V19.Hilb.Geometric
  V19.Hilb.Smooth V19.Hilb.Affine.Descent
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open V19.Cech.Direct V19.Cech.Nerve

abbrev openCube (n : ℕ) (D : Finset (Fin m)) : Cube (R n m) (count m n) :=
  V19.Cech.Direct.cube (coeff (projection n m) ⊤) (uAtlas m n).opens (orderedFamily n D)

def chartFace (hS : S.Nonempty) (D : Finset (Fin m)) :
    (column n D).obj S ≃ₗ[R n m] (openCube n D).obj S :=
  faceRead hS D

lemma chartFace_step (hS : S.Nonempty) (h : S ⊆ T)
    (x : (column n D).obj S) :
    chartFace (hS.mono h) D ((column n D).map h x) =
      (openCube n D).map h (chartFace hS D x) :=
  (faceRead_natural h hS (hS.mono h) D x).symm

def chartIso (n : ℕ) (D : Finset (Fin m)) :
    V19.Cech.Nerve.diagram (column n D) ≅ V19.Cech.Nerve.diagram (openCube n D) :=
  diagramIsoOfFaces (Y := column n D) (Z := openCube n D)
    (fun _ hS => chartFace hS D) (fun _ _ hS h x => chartFace_step hS h x)

def openArrow (n : ℕ) (h : D ⊆ E) : (openCube n D).Hom (openCube n E) :=
  toCube (coeff (projection n m) ⊤) (uAtlas m n).opens (orderedFamilyMap n h)

lemma chartFace_map (hS : S.Nonempty) (h : D ⊆ E)
    (x : (column n D).obj S) :
    chartFace hS E ((inclusion n h).app S x) =
      (openArrow n h).app S (chartFace hS D x) :=
  faceRead_map hS h x

lemma diagramIso_natural {B : Type} [CommRing B] {d : ℕ}
    {X Y Z W : Cube B d} (f : X.Hom Y) (g : Z.Hom W)
    (e : ∀ (S : Finset (Fin d)), S.Nonempty → X.obj S ≃ₗ[B] Z.obj S)
    (u : ∀ (S : Finset (Fin d)), S.Nonempty → Y.obj S ≃ₗ[B] W.obj S)
    (he : ∀ S T (hS : Finset.Nonempty S) (h : S ⊆ T) x,
      e T (hS.mono h) (X.map h x) = Z.map h (e S hS x))
    (hu : ∀ S T (hS : Finset.Nonempty S) (h : S ⊆ T) x,
      u T (hS.mono h) (Y.map h x) = W.map h (u S hS x))
    (hfg : ∀ S hS x, u S hS (f.app S x) = g.app S (e S hS x)) :
    CommSq (V19.Cech.Nerve.sectionMap f) (diagramIsoOfFaces e he).hom
      (diagramIsoOfFaces u hu).hom (V19.Cech.Nerve.sectionMap g) := by
  constructor
  apply NatTrans.ext
  funext S
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact hfg S.val S.property x

lemma chartIso_natural (n : ℕ) (h : D ⊆ E) :
    CommSq (V19.Cech.Nerve.sectionMap (inclusion n h)) (chartIso n D).hom (chartIso n E).hom
      (V19.Cech.Nerve.sectionMap (openArrow n h)) :=
  diagramIso_natural (inclusion n h) (openArrow n h)
    (fun _ hS => chartFace hS D) (fun _ hS => chartFace hS E)
    (fun _ _ hS h x => chartFace_step hS h x) (fun _ _ hS h x => chartFace_step hS h x)
    (fun _ hS x => chartFace_map hS h x)

def toCech (n : ℕ) (D : Finset (Fin m)) :
    markedComplex n D ≅ cochains (coeff (projection n m) ⊤)
      (uAtlas m n).opens (orderedFamily n D) :=
  (nerveIso (column n D)).symm ≪≫
    (Atlas.Presentation.complexes (R n m) _).mapIso (chartIso n D)

theorem toCech_natural (n : ℕ) (h : D ⊆ E) :
    CommSq (addMarks n h) (toCech n D).hom (toCech n E).hom
      (mapDerived (V19.Cech.Nerve.sectionMap (openArrow n h))) :=
  (CommSq.vert_inv (g := nerveIso (column n D)) (h := nerveIso (column n E))
    (nerveIso_natural (inclusion n h))).vert_comp
      ((Atlas.Presentation.complexes (R n m) _).map_commSq (chartIso_natural n h))

end IsoComm.V23.Taut
