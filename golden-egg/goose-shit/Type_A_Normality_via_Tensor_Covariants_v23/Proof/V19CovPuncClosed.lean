import Proof.V19CovPuncYoneda
import Proof.V19CovPuncTensor
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Finite products of reduced schemes over an algebraically closed field
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Hilb.Frame
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {k T B ι : Type} [Field k] [IsAlgClosed k] [CommRing T] [CommRing B]

lemma reduced_affine_pullback [_root_.IsReduced T] [_root_.IsReduced B]
    (f : Global.aff T ⟶ Global.aff k) (g : Global.aff B ⟶ Global.aff k) :
    AlgebraicGeometry.IsReduced (pullback f g) := by
  obtain ⟨a,rfl⟩ := exists_algebra f
  obtain ⟨b,rfl⟩ := exists_algebra g
  have : _root_.IsReduced (T ⊗[k] B) := tensor_reduced
  exact isReduced_of_isOpenImmersion (pullbackSpecIso k T B).hom

lemma reduced_pullback {X Y : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.IsReduced Y] (f : X ⟶ Global.aff k) (g : Y ⟶ Global.aff k) :
    AlgebraicGeometry.IsReduced (pullback f g) := by
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover _
    (Scheme.Pullback.openCoverOfLeftRight X.affineOpenCover.openCover
      Y.affineOpenCover.openCover f g)).mpr
  intro i
  change X.affineOpenCover.I₀ × Y.affineOpenCover.I₀ at i
  exact @reduced_affine_pullback k (X.affineOpenCover.X i.1) (Y.affineOpenCover.X i.2)
    _ _ _ _ (reduced_chart i.1) (reduced_chart i.2)
    (X.affineOpenCover.f i.1 ≫ f) (Y.affineOpenCover.f i.2 ≫ g)

def reducedProp (k : Type) [Field k] : ObjectProperty (OverK k) :=
  fun X => AlgebraicGeometry.IsReduced X.left

omit [IsAlgClosed k] in
lemma terminal_reduced :
    (reducedProp k).IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) := by
  constructor
  rintro X ⟨p⟩
  have hX : IsTerminal X :=
    (IsLimit.equivOfNatIsoOfIso p.diag.uniqueFromEmpty _ _
      (by exact Cone.ext (Iso.refl _) (by rintro ⟨⟨⟩⟩))).toFun p.isLimit
  let e := hX.uniqueUpToIso (Over.mkIdTerminal (X:=Global.aff k))
  have : AlgebraicGeometry.IsReduced ((Over.forget (Global.aff k)).obj (Over.mk (𝟙 (Global.aff k)))) :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Global.aff k))
  exact isReduced_of_isOpenImmersion ((Over.forget _).mapIso e).hom

lemma binary_reduced : (reducedProp k).IsClosedUnderBinaryProducts := by
  constructor
  rintro X ⟨p⟩
  let Y := p.diag.obj ⟨WalkingPair.left⟩
  let Z := p.diag.obj ⟨WalkingPair.right⟩
  have hY : AlgebraicGeometry.IsReduced Y.left := p.prop_diag_obj _
  have hZ : AlgebraicGeometry.IsReduced Z.left := p.prop_diag_obj _
  let e : pair Y Z ≅ p.diag := Discrete.natIso fun ⟨j⟩ => by cases j <;> exact .refl _
  let q := p.toLimitPresentation.changeDiag e
  let c : BinaryFan Y Z := q.cone
  let s := Over.isPullback_of_binaryFan_isLimit c q.isLimit
  have := reduced_pullback Y.hom Z.hom
  exact isReduced_of_isOpenImmersion s.isoPullback.hom

theorem product_reduced [Fintype ι] (W : ι → OverK k)
    (h : ∀ i, AlgebraicGeometry.IsReduced (W i).left) :
    AlgebraicGeometry.IsReduced (∏ᶜ W).left := by
  have := terminal_reduced (k:=k)
  have := binary_reduced (k:=k)
  have : (reducedProp k).IsClosedUnderFiniteProducts := .mk'
  exact (reducedProp k).prop_product (f:=W) h

end IsoComm.V19.Hilb.Punctual
