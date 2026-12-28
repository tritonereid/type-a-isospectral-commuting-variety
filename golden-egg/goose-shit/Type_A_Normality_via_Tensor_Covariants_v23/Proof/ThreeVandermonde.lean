import Proof.ThreeSkew

/-!
# Vanishing supplied by the degree bounds in three slots

For a polynomial homogeneous in the first displacements, bounding the degree
in each of the three original coordinates forces a power of their Vandermonde.
-/

noncomputable section
namespace IsoComm.Three
open MvPolynomial Fischer

variable {d m k e : ℕ} {P : D}

theorem arc_V (l : Fin 3) : ∃ W, edgeArc l V = Polynomial.X * W ∧ W.eval 0 ≠ 0 := by
  let U := Polynomial.C (x (r := 4) 0)
  let W := Polynomial.C (y (r := 4) 0)
  fin_cases l
  · refine ⟨U * W * (Polynomial.X * U - W),?_,?_⟩
    · simp [V,cube,arcX,arcY,U,W]; ring
    · simp [U,W,x,y,X_ne_zero]
  · refine ⟨U * W * (U - Polynomial.X * W),?_,?_⟩
    · simp [V,cube,arcX,arcY,U,W]; ring
    · simp [U,W,x,y,X_ne_zero]
  · refine ⟨-U * (U + Polynomial.X * W) * W,?_,?_⟩
    · simp [V,cube,arcX,arcY,U,W]; ring
    · simp [U,W,x,y,X_ne_zero]

theorem Good.cancel_V (h : Good (d+1) (V*P)) : Good d P := by
  intro l
  obtain ⟨W,hW,hw⟩ := arc_V l
  have hd := h l
  rw [map_mul,hW,pow_succ',mul_assoc,mul_dvd_mul_iff_left Polynomial.X_ne_zero] at hd
  refine Polynomial.prime_X.pow_dvd_of_dvd_mul_left _ ?_ hd
  rw [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero]
  exact hw

theorem Good.cancel_V_pow (h : Good (d+e) (V^e * P)) : Good d P := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ',mul_assoc,← add_assoc] at h
    exact ih h.cancel_V

def tiltVar (a : ℂ) (i : EV 4) : D :=
  if i = .inl 0 then x 0 + C a * y 0 else X i

def tilt (a : ℂ) : D →ₐ[ℂ] D := aeval (tiltVar a)

@[simp] theorem tilt_X (a : ℂ) (i : EV 4) : tilt a (X i) = tiltVar a i := aeval_X _ _
@[simp] theorem tilt_x (a : ℂ) (i : Fin 4) :
    tilt a (x i) = if i = 0 then x 0 + C a * y 0 else x i := by simp [x,tiltVar]
@[simp] theorem tilt_y (a : ℂ) (i : Fin 4) : tilt a (y i) = y i := by simp [y,tiltVar]
@[simp] theorem tilt_z (a : ℂ) (i : Fin 2) : tilt a (z 4 i) = z 4 i := by simp [z,tiltVar]
@[simp] theorem tilt_C (a b : ℂ) : tilt a (C b) = C b := (tilt a).commutes _

theorem untilt (P : D) : tilt (-1) (tilt 1 P) = P := by
  have h : (tilt (-1)).comp (tilt 1) = AlgHom.id ℂ D := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i = .inl 0
    · subst i
      change tilt (-1) (tilt 1 (x 0)) = x 0
      simp
    · simp [tiltVar,hi]
  exact DFunLike.congr_fun h P

theorem tilt_hom (h : IsWeightedHomogeneous u4 P m) :
    IsWeightedHomogeneous u4 (tilt 1 P) m := by
  apply weighted_map _ h
  intro i
  by_cases hi : i = .inl 0
  · subst i
    change IsWeightedHomogeneous _ (tilt 1 (x 0)) _
    simp only [tilt_x,map_one,one_mul]
    exact (isWeightedHomogeneous_X ℂ u4 (.inl 0)).add
      (isWeightedHomogeneous_X ℂ u4 (.inr (.inl 0)))
  · rw [tilt_X,tiltVar,ite_eq_right hi]
    exact isWeightedHomogeneous_X _ _ _

theorem variable_power {σ : Type*} [Fintype σ] {Q : Pol σ} (i : σ)
    (h : ∀ v ∈ Q.support, d ≤ v i) : X i ^ d ∣ Q := by
  rw [Q.as_sum]
  refine Finset.dvd_sum fun v hv => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  apply dvd_mul_of_dvd_right
  exact dvd_trans (pow_dvd_pow (X i) (h v hv))
    (Finset.dvd_prod_of_mem (fun j => (X j : Pol σ) ^ v j) (Finset.mem_univ i))

structure Fit (d : ℕ) (P : D) : Prop where
  first : P.degreeOf (.inl 0) ≤ d
  second : P.degreeOf (.inr (.inl 0)) ≤ d
  third : (tilt 1 P).degreeOf (.inr (.inl 0)) ≤ d

theorem x_power (h : IsWeightedHomogeneous u4 P m) (hy : P.degreeOf (.inr (.inl 0)) ≤ d) :
    x 0 ^ (m-d) ∣ P := by
  apply variable_power
  intro v hv
  have he := h (mem_support_iff.mp hv)
  rw [u4_apply] at he
  have hb := degreeOf_le_iff.mp hy v hv
  omega

theorem Fit.vandermonde (h : Fit d P) (hw : IsWeightedHomogeneous u4 P m) :
    V^(m-d) ∣ P := by
  apply triple_dvd (by decide) (x_power hw h.second)
  · apply variable_power
    intro v hv
    have he := hw (mem_support_iff.mp hv)
    rw [u4_apply] at he
    have hb := degreeOf_le_iff.mp h.first v hv
    omega
  · have hd := map_dvd (tilt (-1)) (x_power (tilt_hom hw) h.third)
    rw [untilt,map_pow,tilt_x,ite_eq_left rfl,map_neg,map_one,neg_mul,one_mul,← sub_eq_add_neg] at hd
    exact hd

theorem lift_fit (P : D) (h : Good d P) (hu : IsWeightedHomogeneous u4 P m)
    (hv : IsWeightedHomogeneous v4 P k) (hs : Fixed P) (hf : Fit d P) : AffineLift d P := by
  by_cases h0 : P = 0
  · rw [h0]; exact .zero _
  let t := m-d
  obtain ⟨Q,he⟩ : V ^ t ∣ P := hf.vandermonde hu
  rw [he] at h0 h hu hv hs ⊢
  obtain ⟨hle,hu'⟩ := weighted_quotient hu (V_u.pow t) h0
  have hv' := (weighted_quotient hv (V_v.pow t) h0).2
  rw [smul_eq_mul] at hle hu'
  simp only [smul_zero,Nat.sub_zero] at hv'
  have hdt : d-t+t = d := by unfold t at *; omega
  have hg : Good (d-t) Q := by
    apply Good.cancel_V_pow (e := t)
    rw [hdt]; exact h
  have hq : Fixed Q := by
    intro a
    apply mul_left_cancel₀ (left_ne_zero_of_mul h0)
    have he' := hs a
    rw [map_mul,map_pow,skew_V] at he'
    exact he'
  have hl := lift_fixed Q hg hu' hv' hq (e := t) (by unfold t at *; omega)
  rwa [hdt] at hl

end IsoComm.Three
