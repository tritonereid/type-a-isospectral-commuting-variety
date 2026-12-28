import Proof.V19DepthJetReconstruct
import Proof.V19DepthCurveInject

/-! # Evaluation at a field-valued interpolation polynomial -/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open MvPolynomial
open scoped Polynomial
variable {n m : ℕ} (a : Fin m → K n m) (F : (K n m)[X])

def test : R n m →+* K n m :=
  eval₂Hom ((embed n m).comp C)
    (Sum.elim (Sum.elim (embed n m ∘ zx m) (embed n m ∘ zy m))
      (Sum.elim a (fun j : Fin m => F.coeff j.val)))

@[simp] lemma test_C (c : ℂ) : test a F (C c) = embed n m (C c) := eval₂Hom_C _ _ _
@[simp] lemma test_zx (i : Fin n) : test a F (zx m i) = embed n m (zx m i) := eval₂Hom_X' _ _ _
@[simp] lemma test_zy (i : Fin n) : test a F (zy m i) = embed n m (zy m i) := eval₂Hom_X' _ _ _
@[simp] lemma test_px (i : Fin m) : test a F (px n i) = a i := eval₂Hom_X' _ _ _
@[simp] lemma test_py (i : Fin m) : test a F (py n i) = F.coeff i.val := eval₂Hom_X' _ _ _

lemma test_eval (hF : F.degree < m) (i : Fin m) : test a F (evaluate n i) = F.eval (a i) := by
  have he := Jet.poly_eval (fun j : Fin m => F.coeff j.val) (a i)
  rw [Jet.poly_eq hF] at he
  simp only [evaluate,map_sum,map_mul,map_pow,test_px,test_py,he]

lemma test_diff (hF : F.degree < m) {j i : Fin m} (hji : a j = a i) :
    test a F (diff n j i) = (Polynomial.derivative F).eval (a i) := by
  have he := Jet.poly_deriv (fun l : Fin m => F.coeff l.val) (a i)
  rw [Jet.poly_eq hF] at he
  rw [diff_specialize (test a F) (j:=j) (i:=i) (by simp [hji])]
  simp only [derivative,map_sum,map_mul,map_pow,map_natCast,test_px,test_py,he]

lemma parametric_test (p : R n m) : Jet.Parametric (fun P => test a P p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [test_C]
    exact Jet.Parametric.const _
  | add _ _ hp hq =>
    simp only [map_add]
    exact Jet.Parametric.add hp hq
  | mul_X _ x hp =>
    simp only [map_mul]
    refine Jet.Parametric.mul hp ?_
    rcases x with ((i|i)|(j|j))
    · change Jet.Parametric (fun P => test a P (zx m i))
      simp only [test_zx]
      exact Jet.Parametric.const _
    · change Jet.Parametric (fun P => test a P (zy m i))
      simp only [test_zy]
      exact Jet.Parametric.const _
    · change Jet.Parametric (fun P => test a P (px n j))
      simp only [test_px]
      exact Jet.Parametric.const _
    · change Jet.Parametric (fun P => test a P (py n j))
      simp only [test_py]
      exact Jet.Parametric.coeff _

lemma test_jac {a b : Fin m → K n m} {F G : (K n m)[X]} (h : Jet.Point a b F G) :
    test a F (jac n m) ≠ 0 := by
  simp only [jac,map_prod,Finset.prod_ne_zero_iff]
  intro i _ j hj
  by_cases he : a j = a i
  · rw [test_diff a F h.degreeF he]
    exact (show Jet.Repeated a i from ⟨j,(Finset.mem_Ioi.mp hj).ne',he⟩).nonzero h.inverse
  · intro hz
    have hd := congrArg (test a F) (diff_mul n j i)
    rw [map_mul,hz,zero_mul,map_sub,test_eval a F h.degreeF,test_eval a F h.degreeF,
      h.values,h.values,eq_comm,sub_eq_zero] at hd
    exact he (by rw [← h.backward j,← h.backward i,hd])

end IsoComm.V19.Hilb.Curve
