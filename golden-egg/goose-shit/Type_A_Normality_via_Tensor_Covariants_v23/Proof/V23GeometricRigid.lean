import Proof.V23GeometricVertical
import Proof.V23GeometricEnd
import Proof.V23GeometricCompare
import Proof.V23McKayLocal
import Proof.V19CxTwistCorrect
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-!
# Rigidity of the dual Procesi bundle

The local Hom groups on all nonempty chart intersections identify with
the regular skew operators. This realizes the acyclic unmarked complex
as the Čech complex for endomorphisms. Computing with an injective
resolution gives vanishing of positive Ext in the actual category of
sheaves of modules.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory
open Scheme.Modules Cech.Direct IsoComm.V19.Hilb.Affine Glued Smooth External Cx
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 90000

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

abbrev procesiCube (n m : ℕ) :=
  Local.homCube (dualBundle n m) (bAtlas n m).opens (bAtlas n m).covering

theorem procesi_acyclic {M : (Glued.base n m).Modules} [M.IsQuasicoherent]
    (I : InjectiveResolution M) : (procesiCube n m).Acyclic I where
  mono S _ := Local.post_injective (T:=dualBundle n m) (U:=baseFace S) (I.ι.f 0)
  start _ hS := column_start I hS
  higher _ hS := column_higher I hS

abbrev EndFace (S : Finset (Fin (count n m))) :=
  Local (dualBundle n m) (dualBundle n m) (baseFace S)

def faceEnd (hS : S.Nonempty) : EndFace S ≃+ Module.End (A S) (Dual S) :=
  (Local.read (baseMap S hS) (baseFace_eq hS)).trans (dualChart hS).conj.toAddEquiv

lemma faceEnd_value (hS : S.Nonempty) (f : EndFace S)
    (x : Sec (baseMap S hS) (dualBundle n m)) :
    faceEnd hS f (dualChart hS x) =
      dualChart hS (Local.app f (baseFace_eq hS).ge x) := by
  change dualChart hS (Local.read (baseMap S hS) (baseFace_eq hS) f
    ((dualChart hS).symm (dualChart hS x))) = _
  rw [LinearEquiv.symm_apply_apply,Local.read_apply]

lemma faceEnd_step (hS : S.Nonempty) (h : S ⊆ T) (f : EndFace S) (x : Dual S) :
    faceEnd (hS.mono h) (Local.restrict (face_mono (bAtlas n m).opens h) f) (dualRes hS h x) =
      dualRes hS h (faceEnd hS f x) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase h))) :=
    Diagram.openInclusion (bAtlas n m) h hS
  obtain ⟨x,rfl⟩ := (dualChart hS).surjective x
  rw [← dualChart_natural,faceEnd_value,faceEnd_value,← dualChart_natural,
    openStep_apply,openStep_apply]
  exact congrArg (dualChart (hS.mono h))
    (f.property (baseFace_eq hS).ge (range_mono (baseMap_comp h hS (hS.mono h))) x)

abbrev emptyCover (n m : ℕ) := twist m (∅ : Finset (Fin n))

def readEnd (hS : S.Nonempty) : EndFace S ≃+ (emptyCover n m).cube.obj S :=
  ((faceEnd hS).trans (dualEnd hS).symm).trans
    (LinearEquiv.ofEq ((emptyCover n m).sec S) ((emptyCover n m).part S)
      ((emptyCover n m).part_eq hS).symm).toAddEquiv

lemma readEnd_step (hS : S.Nonempty) (h : S ⊆ T) (f : EndFace S) :
    readEnd (hS.mono h) (Local.restrict (face_mono (bAtlas n m).opens h) f) =
      (emptyCover n m).cube.map h (readEnd hS f) := by
  apply Subtype.ext
  refine dualEnd_unique hS h ((dualEnd hS).symm (faceEnd hS f))
    ((dualEnd (hS.mono h)).symm (faceEnd (hS.mono h)
      (Local.restrict (face_mono (bAtlas n m).opens h) f))) ?_
  intro x
  rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,faceEnd_step]

def endFaces (n m : ℕ) :
    OnFaces ((procesiCube n m).cube (dualBundle n m)) (emptyCover n m).cube where
  read _ hS := readEnd hS
  natural := fun hS h => readEnd_step hS h

lemma empty_exact (n m : ℕ) (d : ℕ) (x : (emptyCover n m).cube.Term (d+2))
    (h : (emptyCover n m).cube.d (d+2) x = 0) :
    ∃ y, (emptyCover n m).cube.d (d+1) y = x := by
  let D := Bock.augment (emptyCover n m) (K n m)
  exact (D.bound_nil (d+1) x).mp
    (Curve.twist_acyclic n m (d+1) x ((D.cycle_nil (d+1) x).mpr h))

theorem self_positive (n m : ℕ) : (procesiCube n m).PositiveExact (dualBundle n m) :=
  (endFaces n m).transfer (empty_exact n m)

theorem rigid_marked (n m i : ℕ) (hi : 0 < i) :
    Subsingleton (Abelian.Ext.{0} (dualBundle n m) (dualBundle n m) i) :=
  (procesiCube n m).vanishing (injectiveResolution (dualBundle n m))
    (procesi_acyclic _) (self_positive n m) i hi

theorem rigid (m i : ℕ) (hi : 0 < i) :
    Subsingleton (Abelian.Ext.{0} (dualBundle 0 m) (dualBundle 0 m) i) :=
  rigid_marked 0 m i hi

end IsoComm.V19.Hilb.Geometric
