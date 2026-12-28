import Proof.V24LocNatural

/-! # Equivariance of the extension obstruction

The obstruction intertwines an arbitrary pair of input operators once
the map on the open set intertwines their restrictions.
-/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open V19.Cech.Direct DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 70000

variable {X : Scheme.{0}} (V : X.Opens)
  {K L : DerivedCategory.Plus X.Modules}

def obstruct (v : (onOpen V).obj K ⟶ (onOpen V).obj L) :=
  transpose V v ≫ localizationBoundary V L

lemma obstruct_zero (v : (onOpen V).obj K ⟶ (onOpen V).obj L) :
    obstruct V v = 0 ↔ ∃ u : K ⟶ L, (onOpen V).map u = v :=
  (extends_iff V v).symm

lemma transpose_left (v : (onOpen V).obj K ⟶ (onOpen V).obj L) (a : K ⟶ K) :
    DerivedCategory.Plus.ι.map a ≫ transpose V v = transpose V ((onOpen V).map a ≫ v) :=
  (Functor.map_comp _ _ _).symm.trans
    (congrArg DerivedCategory.Plus.ι.map ((adjunction V).homEquiv_naturality_left a v).symm)

lemma transpose_right (v : (onOpen V).obj K ⟶ (onOpen V).obj L) (b : L ⟶ L) :
    transpose V v ≫ DerivedCategory.Plus.ι.map ((returnOpen V).map b) =
      transpose V (v ≫ (onOpen V).map b) :=
  (Functor.map_comp _ _ _).symm.trans
    (congrArg DerivedCategory.Plus.ι.map
      ((adjunction V).homEquiv_naturality_right v ((onOpen V).map b)).symm)

theorem obstruct_commutes (v : (onOpen V).obj K ⟶ (onOpen V).obj L)
    (a : K ⟶ K) (b : L ⟶ L)
    (h : (onOpen V).map a ≫ v = v ≫ (onOpen V).map b) :
    DerivedCategory.Plus.ι.map a ≫ obstruct V v = obstruct V v ≫
      (DerivedCategory.Plus.ι.map ((supported V).rightDerivedFunctorPlus.map b))⟦(1 : ℤ)⟧' := by
  unfold obstruct
  rw [Category.assoc, boundary_natural,← Category.assoc,← Category.assoc,
    transpose_left,transpose_right,h]

end IsoComm.V23.Support
