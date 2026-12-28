import Proof.V23McKayDevissage

/-!
# The isomorphism locus of a transformation of triangulated functors

This supplies the dévissage step that promotes a comparison on sheaves
to a comparison on all bounded complexes with coherent cohomology.
-/

noncomputable section
namespace IsoComm.V23.Integral
open CategoryTheory CategoryTheory.Limits Pretriangulated
open scoped ZeroObject

section
variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (τ : F ⟶ G)

def locus : ObjectProperty C := fun X => IsIso (τ.app X)

instance : (locus τ).IsClosedUnderIsomorphisms where
  of_iso e h := (τ.isIso_app_iff_of_iso e).mp h

variable [HasShift C ℤ] [HasShift D ℤ] [F.CommShift ℤ] [G.CommShift ℤ]
    [τ.CommShift ℤ]

instance : (locus τ).IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift := by
        intro X hX
        have : IsIso (τ.app X) := hX
        change IsIso (τ.app (X⟦n⟧))
        rw [τ.app_shift n]
        infer_instance }

variable [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
    [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] [F.IsTriangulated] [G.IsTriangulated]

instance : (locus τ).ContainsZero where
  exists_zero := ⟨0,isZero_zero _,
    (F.map_isZero (isZero_zero _)).isIso (G.map_isZero (isZero_zero _)) _⟩

def triangleMap (T : Triangle C) :
    F.mapTriangle.obj T ⟶ G.mapTriangle.obj T :=
  Triangle.homMk _ _ (τ.app T.obj₁) (τ.app T.obj₂) (τ.app T.obj₃)
    (τ.naturality _) (τ.naturality _) (by
      dsimp
      rw [Category.assoc,τ.shift_app_comm,τ.naturality_assoc])

instance : (locus τ).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ =>
    isIso₂_of_isIso₁₃ (triangleMap τ T) (F.map_distinguished _ hT)
      (G.map_distinguished _ hT) h₁ h₃

instance : (locus τ).IsTriangulated where

end

attribute [local instance] HasDerivedCategory.standard

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
    {F G : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D}
    [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
    (τ : F ⟶ G) [τ.CommShift ℤ] (P : ObjectProperty C) [McKay.Wide P]

theorem iso_of_heart (h : ∀ X, P X → IsIso (τ.app (McKay.origin X)))
    (Y : DerivedCategory.Plus C) (hY : McKay.source P Y) : IsIso (τ.app Y) :=
  McKay.of_source P (locus τ) h Y hY

def isoOnSource (h : ∀ X, P X → IsIso (τ.app (McKay.origin X))) :
    (McKay.source P).ι ⋙ F ≅ (McKay.source P).ι ⋙ G :=
  have : IsIso (Functor.whiskerLeft (McKay.source P).ι τ) :=
    (NatTrans.isIso_iff_isIso_app _).mpr (fun Y => iso_of_heart τ P h Y.obj Y.property)
  asIso (Functor.whiskerLeft (McKay.source P).ι τ)

end IsoComm.V23.Integral

