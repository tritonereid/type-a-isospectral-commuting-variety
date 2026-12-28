import Proof.V19DepthImage
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Cohomology of the canonical filtration

We work with the canonical t-structure on the derived category, using
its distinguished truncation triangles and the long exact cohomology
sequence. The next stages compare morphisms by climbing this filtration.
-/

noncomputable section
namespace IsoComm.V19.Postnikov
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{max u v} C]
variable {X Y : DerivedCategory C}

abbrev low (n : ℤ) : DerivedCategory C ⥤ DerivedCategory C :=
  TStructure.t.truncLE n
abbrev high (n : ℤ) : DerivedCategory C ⥤ DerivedCategory C :=
  TStructure.t.truncGT n
abbrev inclusion (n : ℤ) (X : DerivedCategory C) : (low n).obj X ⟶ X :=
  (TStructure.t.truncLEι n).app X
abbrev projection (n : ℤ) (X : DerivedCategory C) : X ⟶ (high n).obj X :=
  (TStructure.t.truncGTπ n).app X
abbrev tower (n : ℤ) : DerivedCategory C ⥤ Triangle (DerivedCategory C) :=
  TStructure.t.triangleLEGT n

lemma distinguished (n : ℤ) (X : DerivedCategory C) : (tower n).obj X ∈ distTriang _ :=
  TStructure.t.triangleLEGT_distinguished n X

@[reassoc] lemma natural_low (n : ℤ) (f : X ⟶ Y) :
    (low n).map f ≫ inclusion n Y = inclusion n X ≫ f :=
  (TStructure.t.truncLEι n).naturality f

@[reassoc] lemma natural_high (n : ℤ) (f : X ⟶ Y) :
    f ≫ projection n Y = projection n X ≫ (high n).map f :=
  (TStructure.t.truncGTπ n).naturality f

lemma cohom_low (n i : ℤ) (X : DerivedCategory C) (h : i ≤ n) :
    IsIso ((homologyFunctor C i).map (inclusion n X)) := by
  have : Epi ((homologyFunctor C i).map (inclusion n X)) :=
    (HomologySequence.epi_homologyMap_mor₁_iff _ (distinguished n X) i).mpr
      ((isZero_of_isGE ((high n).obj X) (n+1) i (by omega)).eq_of_tgt _ _)
  have : Mono ((homologyFunctor C i).map (inclusion n X)) :=
    (HomologySequence.mono_homologyMap_mor₁_iff _ (distinguished n X) (i-1) i).mpr
      ((isZero_of_isGE ((high n).obj X) (n+1) (i-1) (by omega)).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

lemma cohom_high (n i : ℤ) (X : DerivedCategory C) (h : n < i) :
    IsIso ((homologyFunctor C i).map (projection n X)) := by
  have : Mono ((homologyFunctor C i).map (projection n X)) :=
    (HomologySequence.mono_homologyMap_mor₂_iff _ (distinguished n X) i).mpr
      ((isZero_of_isLE ((low n).obj X) n i h).eq_of_src _ _)
  have : Epi ((homologyFunctor C i).map (projection n X)) :=
    (HomologySequence.epi_homologyMap_mor₂_iff _ (distinguished n X) i (i+1)).mpr
      ((isZero_of_isLE ((low n).obj X) n (i+1) (by omega)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end IsoComm.V19.Postnikov
