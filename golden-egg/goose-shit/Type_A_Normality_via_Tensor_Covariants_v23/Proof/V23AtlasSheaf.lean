import Proof.V23AtlasPush
import Proof.V23SheafRead

/-! # Comparing endomorphisms in the derived category on the affine target -/
noncomputable section
namespace IsoComm.V23.Affine
open AlgebraicGeometry CategoryTheory DerivedCategory
open V19 V19.Hilb V19.Hilb.Glued V19.Hilb.Glued.Atlas V19.Cech V19.Hyper
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {d : ℕ} {R : CommRingCat.{0}} {C : Atlas d}
  {E : Type} [AddCommGroup E] [Module R E] {B : Cover R E d}
  {p : C.scheme ⟶ Spec R} {a : Over C p} {M : C.scheme.Modules} [M.IsQuasicoherent]
  {Y : External.Model B} (z : Presentation a M Y)

def pushComparison : associated Y.complex ≅ push p M :=
  (realizeIso Y.complex).symm ≪≫ z.compute

theorem pushComparison_natural {u : B.cube.Hom B.cube} {f : M ⟶ M} (h : z.Respects u f) :
    Q.map (onChains (Y.chainEnd u)) ≫ (pushComparison z).hom =
      (pushComparison z).hom ≫ Balance.singleMap (Scheme.Modules.pushforward p) f := by
  rw [← send_map,pushComparison,Iso.trans_hom,Iso.symm_hom,send,Category.assoc,
    Category.assoc,Iso.hom_inv_id_assoc, Category.assoc]
  exact congrArg ((realizeIso Y.complex).inv ≫ ·) (z.compute_natural h)

theorem coherent_iso {X Y : DerivedCategory (Spec R).Modules} (e : X ≅ Y) {b : ℕ}
    (h : coherent X b) : coherent Y b := by
  refine ⟨(isGE_iff _ _).mpr fun i hi => ?_,(isLE_iff _ _).mpr fun i hi => ?_,fun i => ?_⟩
  · exact ((isGE_iff _ _).mp h.1 i hi).of_iso ((homologyFunctor _ i).mapIso e.symm)
  · exact ((isLE_iff _ _).mp h.2.1 i hi).of_iso ((homologyFunctor _ i).mapIso e.symm)
  · exact (SheafOfModules.isFinitePresentation _).prop_of_iso
      ((homologyFunctor _ i).mapIso e) (h.2.2 i)

end IsoComm.V23.Affine
