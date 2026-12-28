import Proof.V19CovFiberDiff
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.FiniteType

/-!
# Finite affine modifications do not increase dimension

A polynomial linear in X with regular leading coefficient is regular. Each
rational generator is therefore represented by a quotient of a polynomial
ring in one variable by an ideal containing a regular element.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Fiber
open scoped nonZeroDivisors
open Polynomial
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

lemma dim_cancel {x y : WithBot ℕ∞} (n : ℕ) (h : x + n ≤ y + n) : x ≤ y := by
  cases x with
  | bot => exact bot_le
  | coe a =>
    cases y with
    | bot => simp at h
    | coe b =>
      rw [← WithBot.coe_natCast,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe] at h
      exact WithBot.coe_le_coe.mpr ((ENat.add_le_add_iff_right (by simp)).mp h)

lemma linear_regular {d : R} (hd : d ∈ R⁰) (a : R) : C d * X - C a ∈ R[X]⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro p hp
  rw [sub_mul,mul_assoc] at hp
  have h := congrArg (fun q : R[X] => q.coeff (p.natDegree + 1)) hp
  rw [coeff_sub,coeff_C_mul,coeff_X_mul,coeff_natDegree,coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),mul_zero,sub_zero,coeff_zero] at h
  exact leadingCoeff_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp hd) _ h)

lemma single_dim [IsNoetherianRing R] (x : A) {d a : R} (hd : d ∈ R⁰)
    (he : algebraMap R A d * x = algebraMap R A a) :
    ringKrullDim (Algebra.adjoin R ({x} : Set A)) ≤ ringKrullDim R := by
  rw [ringKrullDim_eq_of_ringEquiv (Subalgebra.equivOfEq _ _
    (Algebra.adjoin_singleton_eq_range_aeval R x)).toRingEquiv]
  let f : R[X] →ₐ[R] A := aeval x
  have h := ringKrullDim_succ_le_of_surjective f.rangeRestrict.toRingHom
    f.rangeRestrict_surjective (linear_regular hd a) (by
      apply Subtype.ext
      change aeval x (C d * X - C a) = (0 : A)
      rw [map_sub,map_mul,aeval_C,aeval_X,aeval_C,he,sub_self])
  rw [Polynomial.ringKrullDim_of_isNoetherianRing] at h
  exact dim_cancel 1 (by simp only [Nat.cast_one]; exact h)

lemma rational_dim [IsNoetherianRing R] (s : Set A) (hs : s.Finite)
    (h : ∀ x ∈ s, ∃ d a : R,
      algebraMap R A d ∈ A⁰ ∧ algebraMap R A d * x = algebraMap R A a) :
    ringKrullDim (Algebra.adjoin R s) ≤ ringKrullDim R := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    rw [Algebra.adjoin_empty]
    refine ringKrullDim_le_of_surjective (algebraMap R (⊥ : Subalgebra R A)) ?_
    intro y
    obtain ⟨a,ha⟩ := Algebra.mem_bot.mp y.property
    exact ⟨a,Subtype.ext ha⟩
  | @insert x s _ hs ih =>
    let B := Algebra.adjoin R s
    have : Algebra.FiniteType R B := Algebra.FiniteType.adjoin_of_finite hs
    have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
    obtain ⟨d,a,hd,he⟩ := h _ (Set.mem_insert _ _)
    rw [← Set.singleton_union,Set.union_comm,Algebra.adjoin_union_eq_adjoin_adjoin]
    refine le_trans ?_ (ih fun y hy => h y (Set.mem_insert_of_mem _ hy))
    change ringKrullDim (Algebra.adjoin B ({x} : Set A)) ≤ ringKrullDim B
    have hd' : algebraMap R B d ∈ B⁰ :=
      mem_nonZeroDivisors_of_injective (f := B.val) Subtype.val_injective hd
    exact single_dim (R := B) x (a := algebraMap R B a) hd' he

lemma generated_dim [IsNoetherianRing R] (s : Set A) (hs : s.Finite)
    (h : ∀ x ∈ s, ∃ d a : R,
      algebraMap R A d ∈ A⁰ ∧ algebraMap R A d * x = algebraMap R A a)
    (he : Algebra.adjoin R s = ⊤) : ringKrullDim A ≤ ringKrullDim R := by
  have hd := rational_dim s hs h
  rw [he,ringKrullDim_eq_of_ringEquiv (Subalgebra.topEquiv (R := R) (A := A)).toRingEquiv] at hd
  exact hd

end IsoComm.V19.Hilb.Fiber
