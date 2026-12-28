import Proof.V19DepthFamLaw

/-! # Functoriality of the test-ideal construction and its scheme of zeros -/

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
namespace TestIdeal
open Scheme.IdealSheafData

lemma eq_of_kernel (I J : X.IdealSheafData)
    (h : ∀ {Y : Scheme.{0}} (f : Y ⟶ X), I ≤ f.ker ↔ J ≤ f.ker) : I = J := by
  have hi := h I.subschemeι
  have hj := h J.subschemeι
  rw [ker_subschemeι] at hi hj
  exact le_antisymm (hj.mpr le_rfl) (hi.mp le_rfl)

lemma pull_comp (I : TestIdeal X) (f : Y ⟶ X) (g : Z ⟶ Y) :
    (I.pull f).pull g = I.pull (g ≫ f) := by
  unfold pull
  simp only [Category.assoc]

lemma sheaf_pull (I : TestIdeal X) (f : Y ⟶ X) :
    (I.pull f).sheaf = I.sheaf.comap f := by
  apply eq_of_kernel
  intro Z g
  rw [← le_map_iff_comap_le,map_ker,I.le_kernel_iff,(I.pull f).le_kernel_iff,pull_comp]

variable {R : CommRingCat.{0}}

lemma on_spec (I : TestIdeal X) (f : Spec R ⟶ X) :
    (I.sheaf.comap f).ideal ⟨⊤,isAffineOpen_top _⟩ =
      (I.atTest R f).map (Scheme.ΓSpecIso R).inv.hom := by
  rw [← sheaf_pull,I.map]
  change I.atTest _ ((isAffineOpen_top _).fromSpec ≫ f) = _
  rw [IsAffineOpen.fromSpec_top,Scheme.isoSpec_Spec_inv]

lemma test_ker_iff (I : TestIdeal X) (f : Spec R ⟶ X) :
    I.sheaf ≤ f.ker ↔ I.atTest R f = ⊥ := by
  rw [le_kernel_iff,sheaf_pull]
  have hi : Function.Injective (Scheme.ΓSpecIso R).inv.hom :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).1
  rw [← Ideal.map_eq_bot_iff_of_injective hi,← on_spec]
  exact ⟨fun e => by rw [e]; rfl,fun e => ext_of_isAffine e⟩

def lift (I : TestIdeal X) (f : Spec R ⟶ X) (h : I.atTest R f = ⊥) :
    Spec R ⟶ I.sheaf.subscheme :=
  IsClosedImmersion.lift I.sheaf.subschemeι f (by
    rw [ker_subschemeι]
    exact (I.test_ker_iff f).mpr h)

@[reassoc] lemma lift_fac (I : TestIdeal X) (f : Spec R ⟶ X) (h : I.atTest R f = ⊥) :
    I.lift f h ≫ I.sheaf.subschemeι = f :=
  IsClosedImmersion.lift_fac _ _ _

lemma vanish (I : TestIdeal X) (g : Spec R ⟶ I.sheaf.subscheme) :
    I.atTest R (g ≫ I.sheaf.subschemeι) = ⊥ := by
  rw [← test_ker_iff]
  exact (ker_subschemeι I.sheaf).ge.trans (g.le_ker_comp _)

end TestIdeal
end Global
end IsoComm.V19.Hilb.Frame

