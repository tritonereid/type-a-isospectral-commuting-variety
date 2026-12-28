import Proof.V23GeometricContraction
import Proof.V23AtlasOrdered

/-!
# Comparison of the Hom and ordered Čech diagrams over the polynomial ring
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory
open Scheme.Modules Cech Cech.Direct IsoComm.V19.Hilb.Affine
open Glued Smooth External Cx Coloring
open scoped Classical
attribute [local instance] Symmetric.actPoly
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 90000

variable {m : ℕ} {S T : Finset (Fin (count 0 m))}
    (M : (Glued.base 0 m).Modules) [M.IsQuasicoherent]

abbrev orderedCube (M : (Glued.base 0 m).Modules) :=
  cube (coeff (pr₂ 0 m) ⊤) (uAtlas 0 m).opens (P (pr₁ 0 m) M)

def pairChart (hS : S.Nonempty) :
    chartSections (orderedMap S hS) ((overOrdered 0 m).base S) (P (pr₁ 0 m) M) ≃ₗ[R 0 m]
      ((procesiAction m).cube M).obj S where
  toFun := orderedPair M hS
  invFun := (orderedPair M hS).symm
  left_inv := (orderedPair M hS).left_inv
  right_inv := (orderedPair M hS).right_inv
  map_add' := map_add (orderedPair M hS)
  map_smul' p x := by
    change orderedPair M hS (algebraMap (R 0 m) (U S) p •
      (show Sec (orderedMap S hS) (P (pr₁ 0 m) M) from x)) =
      Local.pre (scalarAction m p).unop.asHom (orderedPair M hS x)
    rw [scalar_eq,orderedPair_poly]

def pairFace (hS : S.Nonempty) :
    (orderedCube M).obj S ≃ₗ[R 0 m] ((procesiAction m).cube M).obj S :=
  (readChart (P (pr₁ 0 m) M) ((uAtlas 0 m).face_chart S hS)
    ((overOrdered 0 m).comp S hS)).symm.trans (pairChart M hS)

theorem pairFace_natural (hS : S.Nonempty) (h : S ⊆ T) (x : (orderedCube M).obj S) :
    pairFace M (hS.mono h) ((orderedCube M).map h x) =
      ((procesiAction m).cube M).map h (pairFace M hS x) := by
  let C := uAtlas 0 m
  let N := P (pr₁ 0 m) M
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (ordered_mono h)).toRingHom)) :=
    Diagram.openInclusion (uAtlas 0 m) h hS
  change orderedPair M (hS.mono h) (raw N (C.face_chart T (hS.mono h)).ge
    (raw N (face_mono C.opens h) x)) =
    Local.restrict (face_mono (bAtlas 0 m).opens h)
      (orderedPair M hS (raw N (C.face_chart S hS).ge x))
  rw [← orderedPair_step M hS h,openStep_apply,along,raw_raw]
  exact congrArg (orderedPair M (hS.mono h)) (raw_raw N _ _ _).symm

def diagramIsoOfFaces {B : Type} [CommRing B] {d : ℕ}
    {Y Z : Cube B d}
    (e : ∀ (S : Finset (Fin d)), S.Nonempty → Y.obj S ≃ₗ[B] Z.obj S)
    (he : ∀ (S T : Finset (Fin d)) (hS : S.Nonempty) (h : S ⊆ T) (x : Y.obj S),
      e T (hS.mono h) (Y.map h x) = Z.map h (e S hS x)) :
    Nerve.diagram Y ≅ Nerve.diagram Z :=
  NatIso.ofComponents (fun i => (e i.val i.property).toModuleIso) (by
    intro i j h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact he i.val j.val i.property (leOfHom h) x)

def diagramIso :
    Nerve.diagram ((procesiAction m).cube M) ≅ Nerve.diagram (orderedCube M) :=
  (diagramIsoOfFaces (Y:=orderedCube M) (Z:=(procesiAction m).cube M)
    (fun _ hS => pairFace M hS) (fun _ _ hS h => pairFace_natural M hS h)).symm

end IsoComm.V19.Hilb.Geometric
