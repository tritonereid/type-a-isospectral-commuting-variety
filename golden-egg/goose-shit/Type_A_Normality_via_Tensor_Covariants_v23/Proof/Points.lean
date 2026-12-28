import Proof.Ordered

/-!
# Reduced coordinate rings on all commuting pairs with ordered spectrum

Here `Point` permits arbitrary commuting matrices, including nonsemisimple
ones. The two coordinate rings are defined as polynomial functions by
adjoining all entries and all ordered eigenvalue coordinates inside the
algebras of functions on the respective point sets.

The comparison isomorphisms identify these rings with the rings used in
the normality and extension arguments. In particular restricting a
polynomial function to simultaneous diagonalizations loses no information.
-/

noncomputable section
open Matrix
namespace IsoComm

/-- A commuting pair with an ordering of the joint spectrum, with multiplicities. -/
structure Point (n : ℕ) where
  A : Density.Sq n
  B : Density.Sq n
  a : Fin n → ℂ
  b : Fin n → ℂ
  comm : Commute A B
  spectrum : JointSpectrum A B a b

abbrev SLPoint (n : ℕ) := {p : Point n // p.A.trace = 0 ∧ p.B.trace = 0}

variable {n : ℕ}

/-- Polynomial functions on any family of ordered commuting pairs. -/
def polynomialFunctions {S : Type*} (q : S → Point n) : Subalgebra ℂ (S → ℂ) :=
  Algebra.adjoin ℂ {f | (∃ i j, f = fun p => (q p).A i j) ∨
    (∃ i j, f = fun p => (q p).B i j) ∨ (∃ i, f = fun p => (q p).a i) ∨
    (∃ i, f = fun p => (q p).b i)}

/-- The reduced coordinate ring on all points of the general linear variety. -/
def PointCoord (n : ℕ) := polynomialFunctions (id : Point n → Point n)

/-- The reduced coordinate ring on all points of the traceless variety. -/
def SLPointCoord (n : ℕ) := polynomialFunctions (Subtype.val : SLPoint n → Point n)

namespace Density

/-- The point on the ordered variety defined by a simultaneous diagonalization. -/
def diagPoint (p : Param n) : Point n :=
  ⟨x p, y p, p.2.1, p.2.2, commute_diagonalized p, joint_diagonalized p⟩

/-- Evaluation on the reduced coordinate ring, extended from the diagonal locus. -/
def atPoint (p : Point n) : Coord n →ₐ[ℂ] ℂ := (ordered_lift p.comm p.spectrum).choose

@[simp] theorem atPoint_X (p : Point n) (i j : Fin n) : atPoint p (Xmat n i j) = p.A i j :=
  congrArg (fun A => A i j) (ordered_lift p.comm p.spectrum).choose_spec.1

@[simp] theorem atPoint_Y (p : Point n) (i j : Fin n) : atPoint p (Ymat n i j) = p.B i j :=
  congrArg (fun A => A i j) (ordered_lift p.comm p.spectrum).choose_spec.2.1

@[simp] theorem atPoint_a (p : Point n) (i : Fin n) : atPoint p (eigA i) = p.a i :=
  (ordered_lift p.comm p.spectrum).choose_spec.2.2.1 i

@[simp] theorem atPoint_b (p : Point n) (i : Fin n) : atPoint p (eigB i) = p.b i :=
  (ordered_lift p.comm p.spectrum).choose_spec.2.2.2 i

theorem atPoint_diag (p : Param n) (f : Coord n) : atPoint (diagPoint p) f = value p f := by
  induction f using coord_induction with
  | xEntry i j => exact atPoint_X _ i j
  | yEntry i j => exact atPoint_Y _ i j
  | a i => exact atPoint_a _ i
  | b i => exact atPoint_b _ i
  | scalar r => rw [AlgHom.commutes, AlgHom.commutes]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul _ _ hx hy => rw [map_mul, map_mul, hx, hy]

def onFamily {S : Type*} (q : S → Point n) : Coord n →ₐ[ℂ] (S → ℂ) :=
  AlgHom.pi fun p => atPoint (q p)

lemma onFamily_range {S : Type*} (q : S → Point n) : (onFamily q).range = polynomialFunctions q := by
  have hx (i j : Fin n) : onFamily q (Xmat n i j) = fun p => (q p).A i j :=
    funext fun p => atPoint_X (q p) i j
  have hy (i j : Fin n) : onFamily q (Ymat n i j) = fun p => (q p).B i j :=
    funext fun p => atPoint_Y (q p) i j
  have ha (i : Fin n) : onFamily q (eigA i) = fun p => (q p).a i :=
    funext fun p => atPoint_a (q p) i
  have hb (i : Fin n) : onFamily q (eigB i) = fun p => (q p).b i :=
    funext fun p => atPoint_b (q p) i
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    induction f using coord_induction with
    | xEntry i j => exact Algebra.subset_adjoin (.inl ⟨i,j,hx i j⟩)
    | yEntry i j => exact Algebra.subset_adjoin (.inr (.inl ⟨i,j,hy i j⟩))
    | a i => exact Algebra.subset_adjoin (.inr (.inr (.inl ⟨i,ha i⟩)))
    | b i => exact Algebra.subset_adjoin (.inr (.inr (.inr ⟨i,hb i⟩)))
    | scalar r =>
      change onFamily q (algebraMap ℂ (Coord n) r) ∈ _
      rw [AlgHom.commutes]
      exact (polynomialFunctions q).algebraMap_mem r
    | add _ _ hu hv => rw [map_add]; exact (polynomialFunctions q).add_mem hu hv
    | mul _ _ hu hv => rw [map_mul]; exact (polynomialFunctions q).mul_mem hu hv
  · apply Algebra.adjoin_le
    intro f hf
    rcases hf with ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact ⟨_, hx i j⟩
    · exact ⟨_, hy i j⟩
    · exact ⟨_, ha i⟩
    · exact ⟨_, hb i⟩

theorem onPoints_injective :
    Function.Injective (onFamily (id : Point n → Point n)) := by
  intro f g h
  apply Subtype.ext
  funext p
  change value p f = value p g
  rw [← atPoint_diag, ← atPoint_diag]
  exact congrFun h (diagPoint p)

end Density

open Density

/-- The coordinate ring obtained from the dense parametrization agrees with
polynomial functions on all ordered commuting pairs. -/
def pointEquiv (n : ℕ) : Coord n ≃ₐ[ℂ] PointCoord n :=
  (AlgEquiv.ofInjective _ onPoints_injective).trans
    (Subalgebra.equivOfEq _ _ (onFamily_range id))

theorem pointEquiv_apply (f : Coord n) (p : Point n) :
    (pointEquiv n f).val p = atPoint p f := rfl

@[simp] theorem pointEquiv_diag (f : Coord n) (p : Param n) :
    (pointEquiv n f).val (diagPoint p) = f.val p := atPoint_diag p f

namespace Density

def traceScalar (M : Matrix (Fin n) (Fin n) (Coord n)) : Coord n :=
  (n : ℂ)⁻¹ • M.trace

theorem traceScalar_apply (M : Matrix (Fin n) (Fin n) (Coord n)) (φ : Coord n →ₐ[ℂ] ℂ) :
    φ (traceScalar M) = (φ.mapMatrix M).trace / n := by
  rw [traceScalar, map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]
  unfold Matrix.trace
  rw [map_sum]
  rfl

@[simp] theorem traceScalar_X (p : Param n) :
    (traceScalar (Xmat n)).val p = scalarPart p.2.1 := by
  change value p (traceScalar (Xmat n)) = _
  rw [traceScalar_apply]
  change (x p).trace / n = _
  rw [trace_x_eq_sum]
  rfl

@[simp] theorem traceScalar_Y (p : Param n) :
    (traceScalar (Ymat n)).val p = scalarPart p.2.2 := by
  change value p (traceScalar (Ymat n)) = _
  rw [traceScalar_apply]
  change (y p).trace / n = _
  rw [trace_y_eq_sum]
  rfl

def centered (n : ℕ) : Coord n →ₐ[ℂ] Coord n := (slIncl n).comp (slRestrict n)

theorem centered_X (i j : Fin n) :
    centered n (Xmat n i j) =
      Xmat n i j - (1 : Sq n) i j • traceScalar (Xmat n) := by
  apply Subtype.ext
  funext p
  change x (center p) i j = x p i j - (1 : Sq n) i j * (traceScalar (Xmat n)).val p
  rw [x_center, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, traceScalar_X, mul_comm]

theorem centered_Y (i j : Fin n) :
    centered n (Ymat n i j) =
      Ymat n i j - (1 : Sq n) i j • traceScalar (Ymat n) := by
  apply Subtype.ext
  funext p
  change y (center p) i j = y p i j - (1 : Sq n) i j * (traceScalar (Ymat n)).val p
  rw [y_center, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, traceScalar_Y, mul_comm]

theorem centered_a (i : Fin n) : centered n (eigA i) = eigA i - traceScalar (Xmat n) := by
  apply Subtype.ext
  funext p
  change _ = p.2.1 i - (traceScalar (Xmat n)).val p
  rw [traceScalar_X]
  rfl

theorem centered_b (i : Fin n) : centered n (eigB i) = eigB i - traceScalar (Ymat n) := by
  apply Subtype.ext
  funext p
  change _ = p.2.2 i - (traceScalar (Ymat n)).val p
  rw [traceScalar_Y]
  rfl

theorem atPoint_centered (p : SLPoint n) (f : Coord n) :
    atPoint p.val (centered n f) = atPoint p.val f := by
  have hx : atPoint p.val (traceScalar (Xmat n)) = 0 := by
    rw [traceScalar_apply, show (atPoint p.val).mapMatrix (Xmat n) = p.val.A from
      Matrix.ext (atPoint_X p.val), p.property.1, zero_div]
  have hy : atPoint p.val (traceScalar (Ymat n)) = 0 := by
    rw [traceScalar_apply, show (atPoint p.val).mapMatrix (Ymat n) = p.val.B from
      Matrix.ext (atPoint_Y p.val), p.property.2, zero_div]
  induction f using coord_induction with
  | xEntry i j => rw [centered_X, map_sub, map_smul, hx, smul_zero, sub_zero]
  | yEntry i j => rw [centered_Y, map_sub, map_smul, hy, smul_zero, sub_zero]
  | a i => rw [centered_a, map_sub, hx, sub_zero]
  | b i => rw [centered_b, map_sub, hy, sub_zero]
  | scalar r => rw [AlgHom.commutes]
  | add _ _ hu hv => rw [map_add, map_add, hu, hv, map_add]
  | mul _ _ hu hv => rw [map_mul, map_mul, hu, hv, map_mul]

def onSL (n : ℕ) : CoordSL n →ₐ[ℂ] (SLPoint n → ℂ) :=
  (onFamily (Subtype.val : SLPoint n → Point n)).comp (slIncl n)

lemma onSL_range (n : ℕ) : (onSL n).range = SLPointCoord n := by
  unfold SLPointCoord
  rw [← onFamily_range]
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    exact ⟨slIncl n f, rfl⟩
  · rintro _ ⟨f,rfl⟩
    exact ⟨slRestrict n f, funext fun p => atPoint_centered p f⟩

lemma onSL_injective (hn : 0 < n) : Function.Injective (onSL n) := by
  intro f g h
  apply Subtype.ext
  funext p
  rw [← sl_center_eq hn f p, ← sl_center_eq hn g p]
  change value (center p) (slIncl n f) = value (center p) (slIncl n g)
  rw [← atPoint_diag, ← atPoint_diag]
  exact congrFun h ⟨diagPoint (center p), traceless_center hn p⟩

end Density

/-- The same comparison on the traceless locus. -/
def slPointEquiv (hn : 0 < n) : CoordSL n ≃ₐ[ℂ] SLPointCoord n :=
  (AlgEquiv.ofInjective _ (onSL_injective hn)).trans
    (Subalgebra.equivOfEq _ _ (onSL_range n))

theorem slPointEquiv_apply (hn : 0 < n) (f : Coord n) (p : SLPoint n) :
    (slPointEquiv hn (slRestrict n f)).val p = atPoint p.val f :=
  atPoint_centered p f

theorem normal_pointCoord_iff (n : ℕ) :
    IsIntegrallyClosed (PointCoord n) ↔ IsIntegrallyClosed (Coord n) :=
  ⟨fun _ => IsIntegrallyClosed.of_equiv (pointEquiv n).symm.toRingEquiv,
    fun _ => IsIntegrallyClosed.of_equiv (pointEquiv n).toRingEquiv⟩

theorem normal_slPointCoord_iff (hn : 0 < n) :
    IsIntegrallyClosed (SLPointCoord n) ↔ IsIntegrallyClosed (CoordSL n) :=
  ⟨fun _ => IsIntegrallyClosed.of_equiv (slPointEquiv hn).symm.toRingEquiv,
    fun _ => IsIntegrallyClosed.of_equiv (slPointEquiv hn).toRingEquiv⟩

end IsoComm
