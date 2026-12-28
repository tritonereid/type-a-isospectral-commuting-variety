import Proof.V24SingleMarkFirstPush

/-!
# The two explicit fiber sequences

For both coordinate orders the middle term is the structure sheaf
of the ambient scheme. The second arrow is induced by the quotient
onto the coordinate ring of the reduced union of diagonal graphs.
-/

noncomputable section
namespace IsoComm.V23.SingleMark
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 300000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}
open AlgebraicGeometry CategoryTheory TensorProduct V19.Hilb.Glued V19.Hilb.Geometric
  V19.Hilb.Smooth V19.Hilb.Affine.Descent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsoComm.V23.Taut

open DerivedCategory CategoryTheory.Pretriangulated
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 530000


section Abstract

variable {C : Type 1} [Category.{0} C] [Abelian C] {S : ShortComplex C}
  (hs : S.ShortExact) {X : DerivedCategory C} (e : (singleFunctor _ 0).obj S.X₁ ≅ X)

theorem fiber :
    Triangle.mk (e.inv ≫ (singleFunctor _ 0).map S.f)
      ((singleFunctor _ 0).map S.g) (hs.singleδ ≫ e.hom⟦1⟧') ∈
      distTriang (DerivedCategory C) := by
  apply (distinguished_iff_of_iso (Triangle.isoMk hs.singleTriangle
    (Triangle.mk (e.inv ≫ (singleFunctor _ 0).map S.f)
      ((singleFunctor _ 0).map S.g) (hs.singleδ ≫ e.hom⟦1⟧'))
    e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)).mp hs.singleTriangle_distinguished
  · exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc e _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.id_comp _).symm

end Abstract

def toStructure (n : ℕ) (i : Fin m) :
    productTransform n {i} ⟶ (singleFunctor _ 0).obj (ambient n m) :=
  transformInclusion n i ≫ (zeroPush n m).inv

lemma toStructure_eq (n : ℕ) (i : Fin m) :
    toStructure n i = (onePush n i).inv ≫ (singleFunctor _ 0).map (diagonalInclusion n i) := by
  rw [← cancel_mono (zeroPush n m).hom,toStructure,Category.assoc,Category.assoc,
    onePush_natural,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]

theorem diagonal_fiber (n : ℕ) (i : Fin m) :
    Triangle.mk (toStructure n i) ((singleFunctor _ 0).map (restrictDiagonal n i))
      ((target_exact n i).singleδ ≫ (onePush n i).hom⟦1⟧') ∈ distTriang _ := by
  rw [toStructure_eq]
  exact fiber (target_exact n i) (onePush n i)

abbrev firstRow (n : ℕ) (i : Fin m) :=
  affineRow (B := targetRing m n) (supportIdeal n {i})

theorem first_exact (n : ℕ) (i : Fin m) : (firstRow n i).ShortExact :=
  affineRow_exact (B := targetRing m n) (supportIdeal n {i})

abbrev firstUnion (n : ℕ) (i : Fin m) :=
  (tilde.functor (targetRing m n)).obj (ModuleCat.of (R m n) (R m n ⧸ supportIdeal n {i}))

abbrev firstRestriction (n : ℕ) (i : Fin m) : ambient m n ⟶ firstUnion n i :=
  (firstRow n i).g

theorem first_surjective (n : ℕ) (i : Fin m) : Epi (firstRestriction n i) :=
  (first_exact n i).epi_g

def firstToStructure (n : ℕ) (i : Fin m) :
    firstTransform n {i} ⟶ (singleFunctor _ 0).obj (ambient m n) :=
  (firstOnePush n i).inv ≫ (singleFunctor _ 0).map (firstRow n i).f

theorem first_fiber (n : ℕ) (i : Fin m) :
    Triangle.mk (firstToStructure n i) ((singleFunctor _ 0).map (firstRestriction n i))
      ((first_exact n i).singleδ ≫ (firstOnePush n i).hom⟦1⟧') ∈ distTriang _ :=
  fiber (first_exact n i) (firstOnePush n i)


end IsoComm.V23.SingleMark
