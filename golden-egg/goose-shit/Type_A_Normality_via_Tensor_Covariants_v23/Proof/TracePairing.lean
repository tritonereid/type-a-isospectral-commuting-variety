import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivatives of matrices with fixed spectrum

Over any differential field, if a matrix M satisfies a split polynomial all
of whose roots are constants for D, then tr(T D(M)) vanishes for every T in
the centralizer of M. The proof uses a rank factorization, not a choice of
Jordan form. Factor M-bI = UV through its image. The matrix VU+bI satisfies
the polynomial with one factor removed. Its centralizer contains the induced
action S of T on the image, and tr(T D(UV)) = tr(S D(VU)).
-/

noncomputable section

open Matrix

namespace IsoComm.Tangent

variable {K L A : Type*} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
variable {n m p : ℕ}

abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

/-- A rank factorization together with one-sided inverses. -/
lemma factor_matrix (M : Mat n L) :
    ∃ (m : ℕ) (U : Matrix (Fin n) (Fin m) L) (V : Matrix (Fin m) (Fin n) L)
      (W : Matrix (Fin m) (Fin n) L) (Z : Matrix (Fin n) (Fin m) L),
        M = U * V ∧ W * U = 1 ∧ V * Z = 1 := by
  let e := Pi.basisFun L (Fin n)
  let f := Matrix.toLin e e M
  let b := Module.finBasis L (LinearMap.range f)
  let u := (LinearMap.range f).subtype
  let v := f.rangeRestrict
  obtain ⟨w, hw⟩ := u.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (LinearMap.range f).subtype_injective)
  have hv : Function.Surjective v := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := v.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hv)
  refine ⟨_, LinearMap.toMatrix b e u, LinearMap.toMatrix e b v, LinearMap.toMatrix e b w,
    LinearMap.toMatrix b e z, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp, show u.comp v = f from rfl]
    exact (LinearMap.toMatrix_toLin e e M).symm
  · rw [← LinearMap.toMatrix_comp, hw, LinearMap.toMatrix_id]
  · rw [← LinearMap.toMatrix_comp, hz, LinearMap.toMatrix_id]

lemma deriv_mul [Algebra A L] (D : Derivation K A L)
    (U : Matrix (Fin n) (Fin m) A) (V : Matrix (Fin m) (Fin p) A) :
    (U * V).map D = U.map D * V.map (algebraMap A L) +
      U.map (algebraMap A L) * V.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, Algebra.smul_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_comm, mul_comm (D (U i k))]

lemma deriv_mul_self (D : Derivation K L L) (U : Matrix (Fin n) (Fin m) L)
    (V : Matrix (Fin m) (Fin p) L) : (U * V).map D = U.map D * V + U * V.map D := by
  exact deriv_mul D U V

lemma deriv_scalar (D : Derivation K L L) (b : L) (hb : D b = 0) :
    (b • (1 : Mat n L)).map D = 0 := by
  ext i j
  by_cases h : i = j <;> simp [h,hb]

/-- Ordered product of the linear factors M-bI. -/
def spectralProduct (M : Mat n A) : List A → Mat n A
  | [] => 1
  | b :: l => (M - b • 1) * spectralProduct M l

lemma spectralProduct_intertwines {M : Mat n A} {N : Mat m A}
    {V : Matrix (Fin m) (Fin n) A} (h : N * V = V * M) (l : List A) :
    spectralProduct N l * V = V * spectralProduct M l := by
  induction l with
  | nil => simp [spectralProduct]
  | cons b l ih =>
    rw [spectralProduct, spectralProduct, Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, h, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.mul_one]

lemma trace_switch (D : Derivation K L L) {T : Mat n L} {S : Mat m L}
    {U : Matrix (Fin n) (Fin m) L} {V : Matrix (Fin m) (Fin n) L}
    (hU : T * U = U * S) (hV : S * V = V * T) :
    (T * (U * V).map D).trace = (S * (V * U).map D).trace := by
  rw [deriv_mul_self, deriv_mul_self, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, add_comm]
  congr 1
  · rw [← Matrix.mul_assoc, hU, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  · rw [trace_mul_cycle', ← Matrix.mul_assoc, ← hV, Matrix.mul_assoc]

/-- Trace against the centralizer is zero along a field derivation fixing
every root of a split annihilating polynomial. -/
theorem trace_deriv_zero (D : Derivation K L L) (l : List L)
    (hl : ∀ b ∈ l, D b = 0) (M T : Mat n L)
    (hM : spectralProduct M l = 0) (hT : T * M = M * T) :
    (T * M.map D).trace = 0 := by
  induction l generalizing n with
  | nil =>
    change (1 : Mat n L) = 0 at hM
    rw [← Matrix.one_mul T, hM, Matrix.zero_mul, Matrix.zero_mul, trace_zero]
  | cons b l ih =>
    obtain ⟨m, U, V, W, Z, he, hw, hz⟩ := factor_matrix (M - b • 1)
    let N := V * U + b • (1 : Mat m L)
    have hm : M = U * V + b • 1 := sub_eq_iff_eq_add.mp he
    have hv : N * V = V * M := by
      rw [hm, show N = V * U + b • 1 from rfl, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add,
        Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
    have hN : spectralProduct N l = 0 := by
      rw [spectralProduct, he, Matrix.mul_assoc, ← spectralProduct_intertwines hv] at hM
      have he' := congrArg (fun M' => W * M' * Z) hM
      simp only [← Matrix.mul_assoc, hw, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero] at he'
      rwa [Matrix.mul_assoc, hz, Matrix.mul_one] at he'
    have hUV : T * (U * V) = U * V * T := by
      rw [← he, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, hT]
    let S := W * T * U
    have hV : S * V = V * T := by
      rw [show S = W * T * U from rfl, Matrix.mul_assoc, Matrix.mul_assoc, hUV,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hw, Matrix.one_mul]
    have hU : T * U = U * S := by
      have ht := congrArg (fun M' => M' * Z) hUV
      simp only [Matrix.mul_assoc, hz, Matrix.mul_one] at ht
      rw [ht, ← Matrix.mul_assoc V T, ← hV, Matrix.mul_assoc S, hz, Matrix.mul_one]
    have hS : S * N = N * S := by
      unfold N
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one,
        ← Matrix.mul_assoc, hV, Matrix.mul_assoc, hU, Matrix.mul_assoc]
    have hb := hl b (by simp)
    have htrace := ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)) N S hN hS
    rw [hm, Matrix.map_add D (map_add D), deriv_scalar D b hb, add_zero, trace_switch D hU hV]
    unfold N at htrace
    rwa [Matrix.map_add D (map_add D), deriv_scalar D b hb, add_zero] at htrace

end IsoComm.Tangent
