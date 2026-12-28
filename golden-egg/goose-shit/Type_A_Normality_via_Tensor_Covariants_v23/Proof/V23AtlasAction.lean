import Proof.V23AtlasModel

/-! # Compatible operators on a Čech presentation -/
noncomputable section
namespace IsoComm.V19.Hilb.Glued.Atlas.Presentation
open AlgebraicGeometry CategoryTheory Cech Cech.Direct Cech.Nerve Hilb.Affine
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 80000

variable {d : ℕ} {R : CommRingCat.{0}} {C : Atlas d}
  {E : Type} [AddCommGroup E] [Module R E] {B : Cover R E d}
  {p : C.scheme ⟶ Spec R} {a : Over C p} {M : C.scheme.Modules} {Y : External.Model B}
  (z : Presentation a M Y)

def Respects (u : B.cube.Hom B.cube) (f : M ⟶ M) : Prop :=
  ∀ (i : Patch d) (x : Y.part i.val),
    f.app (C.chartMap i.val i.property ''ᵁ ⊤) (z.iso i.val i.property (x ⟨i.property⟩)) =
      z.iso i.val i.property (((Y.map u).app i.val x) ⟨i.property⟩)

lemma diagram_square {u : B.cube.Hom B.cube} {f : M ⟶ M} (h : z.Respects u f) :
    CommSq (sectionMap (Y.map u)) z.diagramIso.hom z.diagramIso.hom
      (sectionMap (toCube (coeff p ⊤) C.opens f)) := by
  constructor
  apply NatTrans.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let k := (C.face_chart i.val i.property).le
  let v := z.iso i.val i.property
  change raw M k (v (((Y.map u).app i.val x) ⟨i.property⟩)) =
    f.app _ (raw M k (v (x ⟨i.property⟩)))
  exact (congrArg (raw M k) (h i x).symm).trans (raw_hom f k _)

def complexes (R : Type) [CommRing R] (d : ℕ) : Diagram R d ⥤ Hyper.Complex R where
  obj F := derivedSections F
  map f := mapDerived f
  map_id _ := by
    ext i : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Category.comp_id x)
  map_comp _ _ := by
    ext i : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => (Category.assoc x _ _).symm)

def toCech : Y.complex ≅ derivedSections (Nerve.diagram (cube (coeff p ⊤) C.opens M)) :=
  (comparison Y).symm ≪≫ (complexes R d).mapIso z.diagramIso

lemma toCech_natural {u : B.cube.Hom B.cube} {f : M ⟶ M} (h : z.Respects u f) :
    CommSq (Y.chainEnd u) z.toCech.hom z.toCech.hom
      (mapDerived (sectionMap (toCube (coeff p ⊤) C.opens f))) :=
  (CommSq.vert_inv (g := comparison Y) (h := comparison Y) (comparison_natural Y u)).vert_comp
    ((complexes R d).map_commSq (z.diagram_square h))

end IsoComm.V19.Hilb.Glued.Atlas.Presentation
