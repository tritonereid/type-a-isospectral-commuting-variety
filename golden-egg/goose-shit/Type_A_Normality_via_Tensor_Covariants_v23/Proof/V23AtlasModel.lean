import Proof.V23AtlasSections
import Proof.V23AtlasCover
import Proof.V19DepthGlueCartesian

/-!
# Identifying the section diagram of a sheaf from its chart formulas

The structure `Presentation` uses sections of the actual restricted sheaf
and their semilinear restriction maps. Its comparison with the Čech
diagram includes the change of coefficients from the chart to the target.
-/
noncomputable section
namespace IsoComm.V19.Hilb.Glued.Atlas
open AlgebraicGeometry CategoryTheory Cech Cech.Direct Cech.Nerve Hilb.Affine
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 75000

variable {d : ℕ} {R : CommRingCat.{0}} {C : Atlas d}
  {E : Type} [AddCommGroup E] [Module R E] {B : Cover R E d}

/-- The structural map of the atlas in affine coordinates. -/
structure Over (C : Atlas d) (p : C.scheme ⟶ Spec R) where
  base : ∀ S : Finset (Fin d), R ⟶ C.B S
  comp : ∀ S (hs : S.Nonempty), C.chartMap S hs ≫ p = Spec.map (base S)

variable {p : C.scheme ⟶ Spec R}

structure Presentation (a : Over C p) (M : C.scheme.Modules) (Y : External.Model B) where
  iso : ∀ S (hs : S.Nonempty), Y.obj S ≃ₗ[R] chartSections (C.chartMap S hs) (a.base S) M
  natural : ∀ {S T : Finset (Fin d)} (h : S ⊆ T) (hs : S.Nonempty) (ht : T.Nonempty)
    (x : Y.obj S), letI := Diagram.openInclusion C h hs
                   along M (range_mono (f := CommRingCat.ofHom (C.step h))
      (C.chart_comp h hs ht)) (iso S hs x) = iso T ht (Y.res hs h x)

namespace Presentation
variable {a : Over C p} {M : C.scheme.Modules} {Y : External.Model B}
  (z : Presentation a M Y)

def chart (S : Finset (Fin d)) (hs : S.Nonempty) :
    Y.obj S ≃ₗ[R] (cube (coeff p ⊤) C.opens M).obj S :=
  (z.iso S hs).trans (readChart M (C.face_chart S hs) (a.comp S hs))

theorem chart_natural {S T : Finset (Fin d)} (h : S ⊆ T)
    (hs : S.Nonempty) (ht : T.Nonempty) (x : Y.obj S) :
    (cube (coeff p ⊤) C.opens M).map h (z.chart S hs x) = z.chart T ht (Y.res hs h x) := by
  change raw M (face_mono C.opens h) (raw M (C.face_chart S hs).le (z.iso S hs x)) =
    raw M (C.face_chart T ht).le (z.iso T ht (Y.res hs h x))
  rw [← z.natural h hs ht, along, raw_raw]
  exact (raw_raw M _ _ _).symm

def cell (i : Nerve.Open d) :
    (Nerve.diagram Y.cube).obj i ≅ (Nerve.diagram (cube (coeff p ⊤) C.opens M)).obj i :=
  letI : Unique (PLift i.val.Nonempty) := uniqueOfSubsingleton ⟨i.property⟩
  ((LinearEquiv.funUnique (PLift i.val.Nonempty) (↥R) (Y.obj i.val)).trans
    (z.chart i.val i.property)).toModuleIso

def diagramIso :
    Nerve.diagram Y.cube ≅ Nerve.diagram (cube (coeff p ⊤) C.opens M) :=
  NatIso.ofComponents z.cell (by
    intro i j h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change z.chart j.val j.property ((Y.step (leOfHom h) x) ⟨j.property⟩) =
      (cube (coeff p ⊤) C.opens M).map (leOfHom h) (z.chart i.val i.property (x ⟨i.property⟩))
    rw [Y.step_apply i.property, z.chart_natural])

end Presentation
end IsoComm.V19.Hilb.Glued.Atlas
