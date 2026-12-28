import Proof.V24BaseOpenFirst

/-!
# Agreement of the two intrinsic degree-zero coordinate systems

The coordinate system on (5) uses its geometric Čech presentation,
the map of exterior tensor models and the ordering coordinates on the
degree-zero kernel. It is defined independently of the isomorphism
of Proposition 5.1. Under the normalized comparison the ordering
coefficients on the two sides agree before restriction to any open.
-/

noncomputable section
namespace IsoComm.V23.BaseOpen
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000
open AlgebraicGeometry Scheme.Modules
open V19 V19.Cx V19.Hilb V19.Hilb.Incidence
open V19.Hilb.Compare Coloring
variable {n m : ℕ}
open V19.Hyper V19.Hilb.External Sheaves

abbrev coefficients (n m : ℕ) := ModuleCat.of (R n m) (V n m)
abbrev covRead (n m : ℕ) : H (C n m) 0 ≅ coefficients n m :=
  (cglobal n m).symm.toModuleIso

def tensorRead (n m : ℕ) : H (model5 n m).complex 0 ≅ coefficients n m :=
  (homologyFunctor _ 0).mapIso (model5 n m).derived ≪≫ (tglobal n m).symm.toModuleIso

lemma tensor_coordinates (n m : ℕ) :
    (homologyFunctor _ 0).map (compareTensor n m).hom ≫ (tensorRead n m).hom =
      (covRead n m).hom := by
  rw [tensorRead, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, ← Functor.map_comp]
  rw [compareTensor, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨F,rfl⟩ := (cglobal n m).surjective x
  change (tglobal n m).symm ((homologyFunctor _ 0).map (Compare.iso n m).hom
    (cglobal n m F)) = (cglobal n m).symm (cglobal n m F)
  rw [iso_global,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

abbrev ambientRows (n m : ℕ) :=
  (tilde.functor (Sheaves.ring n m)).obj (coefficients n m)

def readCov (n m : ℕ) :
    (homologyFunctor _ 0).obj (covariants n m) ≅ ambientRows n m :=
  IsoComm.V23.Affine.transport (R:=Sheaves.ring n m) 0 (C n m) ≪≫
    (tilde.functor (Sheaves.ring n m)).mapIso (covRead n m)

def readPush (n m : ℕ) :
    (homologyFunctor _ 0).obj (push5 n m) ≅ ambientRows n m :=
  (homologyFunctor _ 0).mapIso (identify5 n m).symm ≪≫
    IsoComm.V23.Affine.transport (R:=Sheaves.ring n m) 0 (model5 n m).complex ≪≫
    (tilde.functor (Sheaves.ring n m)).mapIso (tensorRead n m)

theorem ambient_coordinates (n m : ℕ) :
    (homologyFunctor _ 0).map (geometricComparison n m).hom ≫ (readPush n m).hom =
      (readCov n m).hom := by
  let f := compareTensor n m
  have hn := IsoComm.V23.Affine.transport_natural (R:=Sheaves.ring n m)
    (K:=C n m) (L:=(model5 n m).complex) 0 f.hom
  rw [geometricComparison,Iso.trans_hom,readPush,Iso.trans_hom,
    Functor.mapIso_hom,Iso.symm_hom,← Category.assoc,← Functor.map_comp,
    Category.assoc,Iso.hom_inv_id,Category.comp_id,Iso.trans_hom,← Category.assoc]
  unfold Sheaves.comparison
  change ((homologyFunctor _ 0).map (IsoComm.V23.Affine.send (R:=Sheaves.ring n m)
    (K:=C n m) (L:=(model5 n m).complex) f.hom) ≫ _) ≫ _ = _
  rw [hn,Category.assoc,Functor.mapIso_hom]
  exact congrArg ((IsoComm.V23.Affine.transport (R:=Sheaves.ring n m) 0 (C n m)).hom ≫ ·)
    (((tilde.functor (Sheaves.ring n m)).map_comp _ _).symm.trans
      (congrArg (tilde.functor (Sheaves.ring n m)).map (tensor_coordinates n m)))


end IsoComm.V23.BaseOpen
