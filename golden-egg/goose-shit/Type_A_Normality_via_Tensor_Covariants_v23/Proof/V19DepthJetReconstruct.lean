import Proof.V19DepthJetVanish

/-! # Reconstruction and specialization of the interpolation identity -/

noncomputable section
namespace IsoComm.V19.Hilb.Curve.Jet
open Polynomial
variable {A B : Type*} [CommRing A] [CommRing B] {m : ℕ}

def poly (v : Fin m → A) : A[X] := ∑ i : Fin m, C (v i) * X^i.val

lemma poly_coeff (v : Fin m → A) (i : Fin m) : (poly v).coeff i.val = v i := by
  simp only [poly,finsetSum_coeff,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    exact ite_eq_right (mt Fin.ext (Ne.symm h))
  · simp

lemma poly_degree (v : Fin m → A) : (poly v).degree < m := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro i hi
  simp only [poly,finsetSum_coeff,coeff_C_mul_X_pow]
  exact Finset.sum_eq_zero fun j _ => ite_eq_right (ne_of_gt (j.isLt.trans_le hi))

lemma poly_eq {F : A[X]} (h : F.degree < m) :
    poly (fun i : Fin m => F.coeff i.val) = F := by
  rw [poly,Polynomial.sum_fin (fun n (a : A) => C a * X^n) (by simp) h,sum_C_mul_X_pow_eq]

lemma poly_eval (v : Fin m → A) (x : A) :
    (poly v).eval x = ∑ i : Fin m, x^i.val * v i := by
  simp only [poly,eval_finsetSum,eval_mul_X_pow,eval_C]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma poly_deriv (v : Fin m → A) (x : A) :
    (derivative (poly v)).eval x =
      ∑ i : Fin m, (i.val : A) * x^(i.val - 1) * v i := by
  simp only [poly,_root_.map_sum,derivative_C_mul_X_pow,eval_finsetSum,eval_mul_X_pow,eval_C]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma poly_map (f : A →+* B) (v : Fin m → A) :
    (poly v).map f = poly (fun i => f (v i)) := by
  simp only [poly,Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X]

lemma many_roots [IsDomain A] {ι : Type*} (s : Finset ι) (x : ι → A)
    (hx : Function.Injective x) (P : A[X]) (h : ∀ i ∈ s, P.eval (x i) = 0) :
    (∏ i ∈ s, (X - C (x i))) ∣ P := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show P.IsRoot (x i) from h i (Finset.mem_insert_self _ _))
    rw [Finset.prod_insert hi,hQ]
    apply mul_dvd_mul (dvd_refl _)
    refine ih Q (fun j hj => ?_)
    have hz := h j (Finset.mem_insert_of_mem hj)
    rw [hQ,eval_mul,eval_sub,eval_X,eval_C] at hz
    exact (mul_eq_zero.mp hz).resolve_left
      (sub_ne_zero.mpr (hx.ne (show j ≠ i by rintro rfl; contradiction)))

variable {k : Type*} [Field k]

lemma specialization [IsDomain A] (a b v w : Fin m → A) (ha : Function.Injective a)
    (h : ∀ i, (poly v).eval (a i) = b i) (g : ∀ i, (poly w).eval (b i) = a i)
    (φ : A →+* k) :
    Point (fun i => φ (a i)) (fun i => φ (b i)) (poly (fun i => φ (v i)))
      (poly (fun i => φ (w i))) := by
  refine ⟨poly_degree _,poly_degree _,?_,?_⟩
  · intro i
    rw [← h,poly_eval,poly_eval]
    simp only [_root_.map_sum,_root_.map_mul,_root_.map_pow]
  · have hd := many_roots Finset.univ a ha ((poly w).comp (poly v) - X)
      fun i _ => by rw [eval_sub,eval_comp,h,g,eval_X,sub_self]
    have he := Polynomial.map_dvd φ hd
    simpa only [charpoly,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,map_comp,poly_map]
      using he


lemma Point.eq_right {a b : Fin m → k} {F G H : k[X]}
    (h : Point a b F G) (h' : Point b a H F) : G = H := by
  have h₁ := right_comp h.inverse h'.values
  rw [comp_assoc,X_comp] at h₁
  have h₂ := left_comp h'.inverse G
  rw [comp_X] at h₂
  have h₃ : charpoly b ∣ G - H := by simpa using dvd_sub h₁ h₂
  have h₄ := modByMonic_eq_of_dvd_sub (monic b) h₃
  rwa [(modByMonic_eq_self_iff (monic b)).mpr (by rw [degree]; exact h.degreeG),
    (modByMonic_eq_self_iff (monic b)).mpr (by rw [degree]; exact h'.degreeF)] at h₄

end IsoComm.V19.Hilb.Curve.Jet
