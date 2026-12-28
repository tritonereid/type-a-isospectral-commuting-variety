import Proof.V24BaseOpenDirect

/-!
# Degree-zero comparison before tilde

Build the map from the kernel of the first differential. Equivariance
on each summand uses the precomposition formulas on that kernel.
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

def basic (n m : ℕ) : H (C n m) 0 ≅ H (model5 n m).complex 0 :=
  Compare.degreeZero n m ≪≫ ((homologyFunctor _ 0).mapIso (model5 n m).derived).symm

lemma degreeZero_coeff (F : V n m) :
    (Compare.degreeZero n m).hom (cglobal n m F) = tglobal n m F := by
  apply (Hyper.zeroIso (T n m)).toLinearEquiv.injective
  change (Hyper.zeroIso (T n m)).hom _ = (Hyper.zeroIso (T n m)).hom _
  rw [tglobal_cycle]
  unfold Compare.degreeZero
  rw [atZero_apply,cglobal_cycle]
  change twistH0 m _ (asSupport n m ((covH0 n m).symm (covH0 n m F))) = _
  rw [LinearEquiv.symm_apply_apply]

lemma basic_coordinates (n m : ℕ) :
    (basic n m).hom ≫ (tensorRead n m).hom = (covRead n m).hom := by
  rw [basic,tensorRead,Iso.trans_hom,Iso.trans_hom,Iso.symm_hom,
    Category.assoc,Iso.inv_hom_id_assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨F,rfl⟩ := (cglobal n m).surjective x
  change (tglobal n m).symm ((Compare.degreeZero n m).hom (cglobal n m F)) =
    (cglobal n m).symm (cglobal n m F)
  rw [degreeZero_coeff,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

def tensorEnd : Compare.Action n m → ((model5 n m).complex ⟶ (model5 n m).complex)
  | .inl p => (model5 n m).chainEnd (inputQ Finset.univ p)
  | .inr σ => (model5 n m).chainEnd (inputS Finset.univ σ)

lemma tensorEnd_natural (a : Compare.Action n m) :
    imageMap (tensorEnd a) ≫ (model5 n m).derived.hom =
      (model5 n m).derived.hom ≫ imageMap (ta a) := by
  cases a with
  | inl p => exact (model5 n m).derived_natural (inputQ Finset.univ p)
  | inr σ => exact (model5 n m).derived_natural (inputS Finset.univ σ)

theorem basic_equivariant (a : Compare.Action n m) :
    Hmap (ca a) 0 ≫ (basic n m).hom = (basic n m).hom ≫ Hmap (tensorEnd a) 0 := by
  let e := (homologyFunctor _ 0).mapIso (model5 n m).derived
  have hn : Hmap (tensorEnd a) 0 ≫ e.hom = e.hom ≫ Hmap (ta a) 0 := by
    exact ((homologyFunctor _ 0).map_comp _ _).symm.trans
      ((congrArg (homologyFunctor _ 0).map (tensorEnd_natural a)).trans
        ((homologyFunctor _ 0).map_comp _ _))
  have he : Hmap (ca a) 0 ≫ (Compare.degreeZero n m).hom =
      (Compare.degreeZero n m).hom ≫ Hmap (ta a) 0 := Compare.compatible n m a
  rw [← cancel_mono e.hom]
  change (_ ≫ (Compare.degreeZero n m).hom ≫ e.inv) ≫ _ =
    (((Compare.degreeZero n m).hom ≫ e.inv) ≫ _) ≫ _
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,he,
    Category.assoc,hn,Category.assoc,Iso.inv_hom_id_assoc]


end IsoComm.V23.BaseOpen
