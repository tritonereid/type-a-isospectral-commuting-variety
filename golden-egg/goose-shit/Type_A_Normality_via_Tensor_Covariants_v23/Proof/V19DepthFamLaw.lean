import Proof.V19DepthFamCorrespondence
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Building ideal sheaves from ideals compatible with all affine tests -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Global
open MvPolynomial
variable {n m : ℕ} {S W : Finset (Fin (count n m))}

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {T B D : Type} [CommRing T] [CommRing B] [CommRing D]
  [Algebra ℂ T] [Algebra ℂ B] [Algebra ℂ D]

set_option backward.isDefEq.respectTransparency.types false

variable {X Y Z : Scheme.{0}}

/-- An ideal on every affine test scheme compatible with arbitrary
changes of test ring. -/
structure TestIdeal (X : Scheme.{0}) where
  atTest : ∀ (R : CommRingCat.{0}), (Spec R ⟶ X) → Ideal R
  map : ∀ {R S : CommRingCat.{0}} (f : Spec R ⟶ X) (g : R ⟶ S),
    (atTest R f).map g.hom = atTest S (Spec.map g ≫ f)

namespace TestIdeal

def pull (I : TestIdeal X) (f : Y ⟶ X) : TestIdeal Y where
  atTest _ g := I.atTest _ (g ≫ f)
  map g r := by rw [I.map,Category.assoc]

def sheaf (I : TestIdeal X) : X.IdealSheafData where
  ideal U := I.atTest _ U.property.fromSpec
  map_ideal_basicOpen U f := by
    erw [I.map,U.property.map_fromSpec (X.affineBasicOpen f).property]
    rfl

lemma pull_ideal (I : TestIdeal X) (f : Y ⟶ X) (U : X.affineOpens) (V : Y.affineOpens)
    (e : V.val ≤ f ⁻¹ᵁ U.val) :
    (I.sheaf.ideal U).map (f.appLE U V e).hom = (I.pull f).sheaf.ideal V := by
  change (I.atTest _ U.property.fromSpec).map _ =
    I.atTest _ (V.property.fromSpec ≫ f)
  rw [I.map,IsAffineOpen.SpecMap_appLE_fromSpec]

lemma le_kernel_iff (I : TestIdeal X) (f : Y ⟶ X) :
    I.sheaf ≤ f.ker ↔ (I.pull f).sheaf = ⊥ := by
  constructor
  · intro h
    apply bot_unique
    intro V r hr
    change r = 0
    apply Y.IsSheaf.section_ext
    intro y hy
    obtain ⟨_,⟨U,hU,rfl⟩,hyU,_⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f y)) isOpen_univ
    have hw : y ∈ V.val ⊓ f ⁻¹ᵁ U := ⟨hy,hyU⟩
    obtain ⟨_,⟨W,hW,rfl⟩,hyW,hWV : W ≤ _⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hw (V.val ⊓ f ⁻¹ᵁ U).isOpen
    let e := hWV.trans inf_le_left
    let d := hWV.trans inf_le_right
    refine ⟨W,e,hyW,?_⟩
    have hz : (I.pull f).sheaf.ideal ⟨W,hW⟩ = ⊥ := by
      rw [← I.pull_ideal f ⟨U,hU⟩ _ d,Ideal.map_eq_bot_iff_le_ker]
      intro x hx
      have h0 : (f.app U).hom x = 0 := f.ideal_ker_le ⟨U,hU⟩ (h ⟨U,hU⟩ hx)
      change (Y.presheaf.map (homOfLE d).op).hom ((f.app U).hom x) = 0
      rw [h0,map_zero]
    have hm := (I.pull f).sheaf.ideal_le_comap_ideal
      (U := ⟨W,hW⟩) (V := V) e hr
    rw [hz,Ideal.mem_comap,Ideal.mem_bot] at hm
    rw [map_zero]
    exact hm
  · intro h
    apply Scheme.IdealSheafData.le_ofIdeals_iff.mpr
    intro U x hx
    change (f.app U.val).hom x = 0
    apply Y.IsSheaf.section_ext
    intro y hy
    obtain ⟨_,⟨V,hV,rfl⟩,hyV,hVU : V ≤ _⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hy (f ⁻¹ᵁ U.val).isOpen
    refine ⟨V,hVU,hyV,?_⟩
    have hm : I.sheaf.ideal U ≤ RingHom.ker (f.appLE U V hVU).hom := by
      rw [← Ideal.map_eq_bot_iff_le_ker,I.pull_ideal f U ⟨V,hV⟩,h]
      rfl
    rw [map_zero]
    exact hm hx

end TestIdeal
end Global
end IsoComm.V19.Hilb.Frame

