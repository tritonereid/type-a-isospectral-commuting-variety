import Proof.V23AtlasSheaf

/-! # Identifying an arbitrary affine chart complex with derived direct image -/
noncomputable section
namespace IsoComm.V19.Hilb.Glued.Atlas
open AlgebraicGeometry CategoryTheory Cech Cech.Direct Cech.Nerve Hilb.Affine
open IsoComm.V23.Affine
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 90000

variable {d : ℕ} {R : CommRingCat.{0}} {C : Atlas d} {p : C.scheme ⟶ Spec R}

structure CubePresentation (a : Over C p) (M : C.scheme.Modules) (Y : Cx.Cube R d) where
  iso : ∀ S (hs : S.Nonempty), Y.obj S ≃ₗ[R] chartSections (C.chartMap S hs) (a.base S) M
  natural : ∀ {S T : Finset (Fin d)} (h : S ⊆ T) (hs : S.Nonempty) (ht : T.Nonempty)
    (x : Y.obj S), letI := Diagram.openInclusion C h hs
                   along M (range_mono (f := CommRingCat.ofHom (C.step h))
      (C.chart_comp h hs ht)) (iso S hs x) = iso T ht (Y.map h x)

namespace CubePresentation
variable {a : Over C p} {M : C.scheme.Modules} {Y : Cx.Cube R d}
  (z : CubePresentation a M Y)

def chart (S : Finset (Fin d)) (hs : S.Nonempty) :
    Y.obj S ≃ₗ[R] (cube (coeff p ⊤) C.opens M).obj S :=
  (z.iso S hs).trans (readChart M (C.face_chart S hs) (a.comp S hs))

theorem chart_natural {S T : Finset (Fin d)} (h : S ⊆ T)
    (hs : S.Nonempty) (ht : T.Nonempty) (x : Y.obj S) :
    (cube (coeff p ⊤) C.opens M).map h (z.chart S hs x) = z.chart T ht (Y.map h x) := by
  change raw M (face_mono C.opens h) (raw M (C.face_chart S hs).le (z.iso S hs x)) =
    raw M (C.face_chart T ht).le (z.iso T ht (Y.map h x))
  rw [← z.natural h hs ht, along, raw_raw]
  exact (raw_raw M _ _ _).symm


def diagramIso :
    Nerve.diagram Y ≅ Nerve.diagram (cube (coeff p ⊤) C.opens M) :=
  NatIso.ofComponents (fun i => (z.chart i.val i.property).toModuleIso) (by
    intro i j h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (z.chart_natural (leOfHom h) i.property j.property x).symm)

def compute [M.IsQuasicoherent] (K : Hyper.Complex R)
    (e : K ≅ derivedSections (Nerve.diagram Y)) :
    associated K ≅ push p M :=
  (realizeIso K).symm ≪≫ (applyTilde R).mapIso ((Hyper.imageFunctor R).mapIso
    (e ≪≫ (Presentation.complexes R d).mapIso z.diagramIso)) ≪≫
    pushIso p C.opens (injectiveResolution M) C.covering C.affine_faces

end CubePresentation
end IsoComm.V19.Hilb.Glued.Atlas
