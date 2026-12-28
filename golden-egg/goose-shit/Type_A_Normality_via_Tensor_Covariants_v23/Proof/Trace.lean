import Proof.Basic
import Proof.Retract
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Scalar splitting and the traceless variety

A simultaneous diagonalization gives two ordered lists of eigenvalues.  Subtracting
the mean from each list subtracts the corresponding scalar matrix.  The resulting
map is a polynomial retraction onto precisely the trace-zero locus.  Its pullback
on functions embeds the reduced coordinate ring of that locus into the original
one and has a left inverse.  We descend the domain property and integral closedness
through these maps.
-/

noncomputable section

open Matrix

namespace IsoComm

variable {n : ℕ}

/-- The scalar part of a matrix with this ordered spectrum. -/
def scalarPart (a : Fin n → ℂ) : ℂ := (∑ i, a i) / n

/-- Subtract the scalar part while retaining the simultaneous basis and ordering. -/
def center (p : Param n) : Param n :=
  (p.1, (fun i => p.2.1 i - scalarPart p.2.1),
    fun i => p.2.2 i - scalarPart p.2.2)

/-- The simultaneous diagonalizations with both traces equal to zero. -/
def Traceless (p : Param n) : Prop := (x p).trace = 0 ∧ (y p).trace = 0

private theorem trace_conjugate_diag (g : GL (Fin n) ℂ) (a : Fin n → ℂ) :
    (g.val * diagonal a * (g⁻¹).val).trace = ∑ i, a i := by
  rw [trace_mul_cycle, g.inv_mul, one_mul, trace_diagonal]

theorem trace_x_eq_sum (p : Param n) : (x p).trace = ∑ i, p.2.1 i :=
  trace_conjugate_diag p.1 p.2.1

theorem trace_y_eq_sum (p : Param n) : (y p).trace = ∑ i, p.2.2 i :=
  trace_conjugate_diag p.1 p.2.2

private theorem conjugate_diag_sub (g : GL (Fin n) ℂ) (a : Fin n → ℂ) (c : ℂ) :
    g.val * diagonal (fun i => a i - c) * (g⁻¹).val =
      g.val * diagonal a * (g⁻¹).val - c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [← diagonal_sub a (fun _ => c), ← smul_one_eq_diagonal, mul_sub, sub_mul,
    mul_smul_comm, mul_one, smul_mul_assoc, g.mul_inv]

theorem x_center (p : Param n) : x (center p) = x p - scalarPart p.2.1 • 1 :=
  conjugate_diag_sub p.1 p.2.1 _

theorem y_center (p : Param n) : y (center p) = y p - scalarPart p.2.2 • 1 :=
  conjugate_diag_sub p.1 p.2.2 _

private theorem sum_sub_scalarPart (hn : 0 < n) (a : Fin n → ℂ) :
    ∑ i, (a i - scalarPart a) = 0 := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, scalarPart, mul_div_cancel₀ _ hn', sub_self]

theorem traceless_center (hn : 0 < n) (p : Param n) : Traceless (center p) := by
  rw [Traceless, trace_x_eq_sum, trace_y_eq_sum]
  exact ⟨sum_sub_scalarPart hn p.2.1, sum_sub_scalarPart hn p.2.2⟩

theorem center_of_traceless {p : Param n} (hp : Traceless p) : center p = p := by
  rw [Traceless, trace_x_eq_sum, trace_y_eq_sum] at hp
  simp [center, scalarPart, hp.1, hp.2]

theorem range_center (hn : 0 < n) : Set.range (@center n) = {p | Traceless p} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact traceless_center hn q
  · exact fun hp => ⟨p, center_of_traceless hp⟩

theorem center_center (hn : 0 < n) (p : Param n) : center (center p) = center p :=
  center_of_traceless (traceless_center hn p)

/-- Pull back complex-valued functions by centering the eigenvalues. -/
def centerPull (n : ℕ) : (Param n → ℂ) →ₐ[ℂ] (Param n → ℂ) :=
  AlgHom.pi fun p => Pi.evalAlgHom ℂ (fun _ : Param n => ℂ) (center p)

@[simp] theorem centerPull_apply (f : Param n → ℂ) (p : Param n) :
    centerPull n f p = f (center p) := rfl

/-- Reduced coordinate ring of the traceless locus, realized by evaluating
the ambient coordinate functions on centered parameters. -/
def CoordSL (n : ℕ) : Subalgebra ℂ (Param n → ℂ) :=
  (Coord n).map (centerPull n)

/-- Equality after centering is exactly equality on trace-zero parameters. -/
theorem centerPull_eq_iff (hn : 0 < n) {f g : Param n → ℂ} :
    centerPull n f = centerPull n g ↔ ∀ p, Traceless p → f p = g p := by
  constructor
  · intro h p hp
    simpa only [centerPull_apply, center_of_traceless hp] using congrFun h p
  · intro h
    exact funext fun p => h _ (traceless_center hn p)

private theorem scalarPart_mem (a : Param n → Fin n → ℂ)
    (ha : ∀ i, (fun p => a p i) ∈ Coord n) :
    (fun p => scalarPart (a p)) ∈ Coord n := by
  have h : (fun p => scalarPart (a p)) =
      (n : ℂ)⁻¹ • ∑ i, (fun p => a p i) := by
    funext p
    simp only [scalarPart, div_eq_mul_inv, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      mul_comm]
  rw [h]
  exact (Coord n).smul_mem ((Coord n).sum_mem fun i _ => ha i) _

theorem scalarPart_x_mem (n : ℕ) : (fun p : Param n => scalarPart p.2.1) ∈ Coord n :=
  scalarPart_mem _ fun i => Algebra.subset_adjoin (.inr (.inr (.inl ⟨i, rfl⟩)))

theorem scalarPart_y_mem (n : ℕ) : (fun p : Param n => scalarPart p.2.2) ∈ Coord n :=
  scalarPart_mem _ fun i => Algebra.subset_adjoin (.inr (.inr (.inr ⟨i, rfl⟩)))

private theorem scalar_entry_mem {a : Param n → ℂ} (ha : a ∈ Coord n) (i j : Fin n) :
    (fun p => (a p • (1 : Matrix (Fin n) (Fin n) ℂ)) i j) ∈ Coord n := by
  have h := (Coord n).mul_mem ha ((Coord n).algebraMap_mem
    ((1 : Matrix (Fin n) (Fin n) ℂ) i j))
  exact h

/-- Centering preserves regular functions since both scalar parts are regular. -/
theorem coordSL_le (n : ℕ) : CoordSL n ≤ Coord n := by
  apply Subalgebra.map_le.mpr
  apply Algebra.adjoin_le
  intro f hf
  change centerPull n f ∈ Coord n
  rcases hf with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have hx : (fun p : Param n => x p i j) ∈ Coord n :=
      Algebra.subset_adjoin (.inl ⟨i, j, rfl⟩)
    change (fun p : Param n => x (center p) i j) ∈ Coord n
    simp only [x_center, Matrix.sub_apply]
    exact (Coord n).sub_mem hx (scalar_entry_mem (scalarPart_x_mem n) i j)
  · have hy : (fun p : Param n => y p i j) ∈ Coord n :=
      Algebra.subset_adjoin (.inr (.inl ⟨i, j, rfl⟩))
    change (fun p : Param n => y (center p) i j) ∈ Coord n
    simp only [y_center, Matrix.sub_apply]
    exact (Coord n).sub_mem hy (scalar_entry_mem (scalarPart_y_mem n) i j)
  · have ha : (fun p : Param n => p.2.1 i) ∈ Coord n :=
      Algebra.subset_adjoin (.inr (.inr (.inl ⟨i, rfl⟩)))
    exact (Coord n).sub_mem ha (scalarPart_x_mem n)
  · have hb : (fun p : Param n => p.2.2 i) ∈ Coord n :=
      Algebra.subset_adjoin (.inr (.inr (.inr ⟨i, rfl⟩)))
    exact (Coord n).sub_mem hb (scalarPart_y_mem n)

/-- Extend functions by centering both matrices before evaluation. -/
def slIncl (n : ℕ) : CoordSL n →ₐ[ℂ] Coord n := Subalgebra.inclusion (coordSL_le n)

/-- Restrict regular functions to trace-zero pairs. -/
def slRestrict (n : ℕ) : Coord n →ₐ[ℂ] CoordSL n :=
  ((centerPull n).comp (Coord n).val).codRestrict (CoordSL n)
    (fun f => Subalgebra.mem_map.mpr ⟨f.val, f.property, rfl⟩)

@[simp] theorem slIncl_apply (f : CoordSL n) (p : Param n) :
    (slIncl n f).val p = f.val p := rfl

@[simp] theorem slRestrict_apply (f : Coord n) (p : Param n) :
    (slRestrict n f).val p = f.val (center p) := rfl

theorem sl_center_eq (hn : 0 < n) (f : CoordSL n) (p : Param n) :
    f.val (center p) = f.val p := by
  obtain ⟨g, _, hg⟩ := Subalgebra.mem_map.mp f.property
  rw [← hg, centerPull_apply, centerPull_apply, center_center hn]

theorem sl_leftInverse (hn : 0 < n) : Function.LeftInverse (slRestrict n) (slIncl n) :=
  fun f => Subtype.ext (funext (sl_center_eq hn f))

instance domainSL_of_domain [IsDomain (Coord n)] : IsDomain (CoordSL n) :=
  (Subalgebra.inclusion_injective (coordSL_le n)).isDomain (slIncl n)

theorem normalSL_of_normal (hn : 0 < n) [IsDomain (Coord n)] [IsIntegrallyClosed (Coord n)] :
    IsIntegrallyClosed (CoordSL n) :=
  integrallyClosed_retract (slIncl n).toRingHom (slRestrict n).toRingHom (sl_leftInverse hn)

end IsoComm
