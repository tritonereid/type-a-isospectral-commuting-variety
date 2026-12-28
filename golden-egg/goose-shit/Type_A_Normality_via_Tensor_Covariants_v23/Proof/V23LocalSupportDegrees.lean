import Proof.V19CxBalancePlus
import Mathlib.CategoryTheory.Abelian.RightDerived

/-! # From the bounded below right derived functor to its individual degrees -/

noncomputable section
namespace IsoComm.V23.Support
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open V19.Cech.Balance
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
attribute [local instance] HasDerivedCategory.standard
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
  (G : C ⥤ D) [G.Additive]

local notation "e" => ComplexShape.embeddingUpNat
variable (K : CochainComplex C ℕ)

private def extendComponent (i : ℤ) :
    G.obj ((K.extend e).X i) ≅ (((G.mapHomologicalComplex _).obj K).extend e).X i :=
  if h : 0 ≤ i then
    let hi : ComplexShape.embeddingUpNat.f i.toNat = i := Int.toNat_of_nonneg h
    G.mapIso (K.extendXIso e hi) ≪≫
      (((G.mapHomologicalComplex _).obj K).extendXIso e hi).symm
  else
    let hi : ∀ j, ComplexShape.embeddingUpNat.f j ≠ i := fun j => show (j : ℤ) ≠ i by omega
    (G.map_isZero (K.isZero_extend_X e i hi)).isoZero ≪≫
      (((G.mapHomologicalComplex _).obj K).isZero_extend_X e i hi).isoZero.symm

private def extendMapIso :
    (G.mapHomologicalComplex _).obj (K.extend e) ≅
      ((G.mapHomologicalComplex _).obj K).extend e :=
  HomologicalComplex.Hom.isoOfComponents (extendComponent G K) (by
    intro i j hij
    by_cases hi : 0 ≤ i
    · have hj : 0 ≤ j := by change i + 1 = j at hij; omega
      have ui : ComplexShape.embeddingUpNat.f i.toNat = i := Int.toNat_of_nonneg hi
      have uj : ComplexShape.embeddingUpNat.f j.toNat = j := Int.toNat_of_nonneg hj
      simp only [Functor.mapHomologicalComplex_obj_d, extendComponent, dite_eq_left hi, dite_eq_left hj,
        Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      rw [K.extend_d_eq e ui uj, ((G.mapHomologicalComplex _).obj K).extend_d_eq e ui uj]
      simp only [Functor.mapHomologicalComplex_obj_d, Category.assoc, Iso.inv_hom_id_assoc,
        Functor.map_comp, Iso.inv_hom_id_map_assoc]
    · have h := K.isZero_extend_X e i (fun j => show (j : ℤ) ≠ i by omega)
      exact (G.map_isZero h).eq_of_src _ _)

variable [EnoughInjectives C]

/-- The cohomology of the actual derived functor on a module agrees with
the individual right derived functors defined by injective resolutions. -/
def onSingleCohomology (M : C) (d : ℕ) :
    (DerivedCategory.homologyFunctor _ (d : ℤ)).obj (onSingle G M) ≅
      (G.rightDerived d).obj M := by
  let I := injectiveResolution M
  let K := (G.mapHomologicalComplex _).obj I.cocomplex
  let a := (injectiveComparison G I).symm ≪≫
    DerivedCategory.Q.mapIso (extendMapIso G I.cocomplex)
  exact (DerivedCategory.homologyFunctor _ (d : ℤ)).mapIso a ≪≫
    (DerivedCategory.homologyFunctorFactors _ (d : ℤ)).app (K.extend e) ≪≫
    K.extendHomologyIso e (show ComplexShape.embeddingUpNat.f d = (d : ℤ) from rfl) ≪≫
    (I.isoRightDerivedObj G d).symm

end IsoComm.V23.Support
