import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Coprime.Lemmas
/-!
# One-parameter vanishing and clustered interpolation

A polynomial in the scaling variable with strictly positive lowest
exponent cannot agree with a polynomial in the inverse parameter.
For a tuple of support values we also construct a polynomial constant
to arbitrary order along each cluster.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve.Jet
open Polynomial
variable {k : Type*} [Field k]

theorem opposite [Infinite k] (f g : k[X]) {r : ℕ} (hr : 0 < r)
    (h : ∀ t : k, t ≠ 0 → g.eval t⁻¹ = t ^ r * f.eval t) : f = 0 := by
  have he : reflect g.natDegree g = X^(r + g.natDegree) * f := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_univ.sdiff (Set.finite_singleton 0)).mono ?_
    intro t ht
    have ht' : t ≠ 0 := ht.2
    let := invertibleOfNonzero (inv_ne_zero ht')
    have he' := eval₂_reflect_mul_pow (RingHom.id k) t⁻¹ g.natDegree g le_rfl
    rw [invOf_eq_inv,inv_inv,eval₂_id,eval₂_id,inv_pow,h t ht'] at he'
    change eval t (reflect _ _) = eval t _
    rw [eval_mul,eval_pow,eval_X,pow_add, mul_right_comm, ← he', inv_mul_cancel_right₀
      (pow_ne_zero g.natDegree ht')]
  by_contra hf
  have hdeg : (reflect g.natDegree g).natDegree ≤ g.natDegree := by
    simpa using (natDegree_reflect_le (N:=g.natDegree) (p:=g))
  rw [he,natDegree_mul (pow_ne_zero _ X_ne_zero) hf,natDegree_X_pow] at hdeg
  omega

theorem interpolate (s : Set k) (hs : s.Finite) (b : k → k) (N : ℕ) :
    ∃ E : k[X], ∀ a ∈ s, (X - C a)^N ∣ E - C (b a) := by
  let := hs.to_subtype
  let F : s → Ideal k[X] := fun a => Ideal.span {(X - C a.val)^N}
  have hF : Pairwise (Function.onFun IsCoprime F) := by
    intro a c h
    exact (Ideal.isCoprime_span_singleton_iff _ _).mpr
      (IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr (mt Subtype.ext h)).isUnit))
  obtain ⟨w,hw⟩ := (Ideal.quotientInfRingEquivPiQuotient F hF).surjective
    fun a => Ideal.Quotient.mk (F a) (C (b a.val))
  obtain ⟨E,rfl⟩ := Ideal.Quotient.mk_surjective w
  refine ⟨E,fun a ha => Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)⟩
  simpa only [Ideal.quotientInfRingEquivPiQuotient_mk_apply] using congrFun hw ⟨a,ha⟩

end IsoComm.V19.Hilb.Curve.Jet
