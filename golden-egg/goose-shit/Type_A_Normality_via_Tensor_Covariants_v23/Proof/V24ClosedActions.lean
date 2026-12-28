import Proof.V24ClosedHom
import Proof.V24EdgeShift

/-! # The obstruction as a morphism of modules with operators

For a closed immersion, the canonical connecting map gives a module
morphism on the closed subspace. Its vanishing is equivalent to the
existence of an extension. All steps intertwine the two input actions.
-/

noncomputable section
namespace IsoComm.V23.Closed
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open Ringed DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 78000
variable {Y Z : Scheme.{0}} (i : Z ⟶ Y)

variable [IsClosedImmersion i]
variable {K L : DerivedCategory.Plus Y.Modules}

abbrev fromAction (a : K ⟶ K) (d : ℤ) : inDegree i K d ⟶ inDegree i K d :=
  (Ringed.pull i).map ((homologyFunctor _ d).map a.hom)

lemma direct_natural (b : L ⟶ L) :
    ((Support.supported (complement i)).rightDerivedFunctorPlus.map b).hom ≫
      (asDirect i L).hom = (asDirect i L).hom ≫
      ((directD i).map ((Ringed.derived i).map b)).hom :=
  ((returnIso i).hom.naturality b) |> congrArg DerivedCategory.Plus.ι.map

lemma homShifted_commutes (a : K ⟶ K) (b : L ⟶ L)
    (f : K.obj ⟶ (Support.total (Support.supported (complement i)) L)⟦(1 : ℤ)⟧)
    (h : a.hom ≫ f = f ≫
      ((Support.supported (complement i)).rightDerivedFunctorPlus.map b).hom⟦(1 : ℤ)⟧') :
    ((inverseD i).map a).hom ≫ homShifted i K L f =
      homShifted i K L f ≫ ((Ringed.derived i).map b).hom⟦(1 : ℤ)⟧' := by
  have hb := congrArg (shiftFunctor _ (1 : ℤ)).map (direct_natural i b)
  simp only [Functor.map_comp] at hb
  exact Edge.adjointShift_commutes (adjD i) 1 a ((Ringed.derived i).map b) _
    (Edge.change_commutes (Iso.refl _) ((shiftFunctor _ (1 : ℤ)).mapIso (asDirect i L))
      _ _ _ h _ _ (by simp) hb)

variable {r : ℤ} (hk : Upper i K r) (hl : Lower i L r)

def obstruction (v : (Support.onOpen (complement i)).obj K ⟶
    (Support.onOpen (complement i)).obj L) :
    inDegree i K (r-1) ⟶ (localCohomology i r).obj L :=
  obstructionGroup i K L r hk hl (Support.obstruct (complement i) v)

include hk hl in
theorem obstruction_zero (v : (Support.onOpen (complement i)).obj K ⟶
    (Support.onOpen (complement i)).obj L) :
    obstruction i hk hl v = 0 ↔
      ∃ u : K ⟶ L, (Support.onOpen (complement i)).map u = v := by
  rw [obstruction, map_eq_zero_iff _ (AddEquiv.injective _)]
  exact Support.obstruct_zero (complement i) v

include hk hl in
theorem obstruction_commutes
    (v : (Support.onOpen (complement i)).obj K ⟶ (Support.onOpen (complement i)).obj L)
    (a : K ⟶ K) (b : L ⟶ L)
    (h : (Support.onOpen (complement i)).map a ≫ v =
      v ≫ (Support.onOpen (complement i)).map b) :
    fromAction i a (r-1) ≫ obstruction i hk hl v =
      obstruction i hk hl v ≫ (localCohomology i r).map b := by
  have := upper i K r hk
  have := lower i L r hl
  have hw := homShifted_commutes i a b _ (Support.obstruct_commutes (complement i) v a b h)
  have he := Edge.shifted_commutes r _ _ _ hw
  exact Edge.change_commutes (sourceIso i K (r-1)) (Iso.refl _) _ _ _ he _ _
    ((exactCohomology (Ringed.pull i) (r-1)).hom.naturality a) (by simp)

end IsoComm.V23.Closed
