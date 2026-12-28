import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# The long exact step for a short exact sequence in degree zero

The canonical triangle of a short exact sequence lifts to the
bounded-below derived category. After application of a triangulated
functor the preceding cohomology of the quotient controls the kernel.
-/

noncomputable section
namespace IsoComm.V23.TestPush
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
    {S : ShortComplex C} (hS : S.ShortExact)

abbrev single (C : Type 1) [Category.{0} C] [Abelian C] :=
  DerivedCategory.Plus.singleFunctor C 0

def boundary : (single C).obj S.X₃ ⟶ ((single C).obj S.X₁)⟦(1 : ℤ)⟧ :=
  DerivedCategory.Plus.ι.preimage
    (hS.singleδ ≫ (DerivedCategory.Plus.ι.commShiftIso 1).inv.app ((single C).obj S.X₁))

def row : Triangle (DerivedCategory.Plus C) :=
  Triangle.mk ((single C).map S.f) ((single C).map S.g) (boundary hS)

theorem distinguished :
    row hS ∈ distTriang (DerivedCategory.Plus C) := by
  apply (DerivedCategory.Plus.ι.map_distinguished_iff _).mp
  have hm : DerivedCategory.Plus.ι.map (boundary hS) ≫
      (DerivedCategory.Plus.ι.commShiftIso 1).hom.app ((single C).obj S.X₁) =
        hS.singleδ := by
    rw [boundary, Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  change Triangle.mk ((DerivedCategory.singleFunctor C 0).map S.f)
    ((DerivedCategory.singleFunctor C 0).map S.g) _ ∈ distTriang (DerivedCategory C)
  erw [hm]
  exact hS.singleTriangle_distinguished

variable (G : DerivedCategory.Plus C ⥤ DerivedCategory D) [G.CommShift ℤ]
    [G.IsTriangulated]

abbrev degree (a : ℤ) : C ⥤ D := single C ⋙ G ⋙ homologyFunctor _ a

def image : Triangle (DerivedCategory D) := G.mapTriangle.obj (row hS)

theorem image_distinguished : image hS G ∈ distTriang (DerivedCategory D) :=
  G.map_distinguished _ (distinguished hS)

def connecting (a : ℤ) :
    (degree G (a-1)).obj S.X₃ ⟶ (degree G a).obj S.X₁ :=
  HomologySequence.δ (image hS G) (a-1) a

lemma connecting_zero (a : ℤ) :
    connecting hS G a ≫ (degree G a).map S.f = 0 :=
  HomologySequence.δ_comp _ (image_distinguished hS G) (a-1) a

theorem exact_step (a : ℤ) :
    (ShortComplex.mk _ _ (connecting_zero hS G a)).Exact :=
  HomologySequence.exact₁ _ (image_distinguished hS G) (a-1) a

include hS in
theorem mono_step (a : ℤ) (h : IsZero ((degree G (a-1)).obj S.X₃)) :
    Mono ((degree G a).map S.f) :=
  (exact_step hS G a).mono_g (h.eq_of_src _ _)

end IsoComm.V23.TestPush
