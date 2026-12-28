import Proof.ThreeAffine

/-!
# Removing a highest-weight minor

An affine polynomial homogeneous of positive degree in the last displacement
and unchanged by adding the first displacement to it vanishes whenever the
two displacements are proportional. Removing their minor lowers the prescribed
order and both degrees by one.
-/

noncomputable section
namespace IsoComm.Three

open MvPolynomial Fischer

def indicator (j i : Fin 4) : ℕ := if i = j then 1 else 0
def u4 : EV 4 → ℕ := edgeWeight (indicator 0) (fun _ => 0)
def v4 : EV 4 → ℕ := edgeWeight (indicator 3) (fun _ => 0)

theorem u4_apply (m : EV 4 →₀ ℕ) : Finsupp.weight u4 m = m (.inl 0) + m (.inr (.inl 0)) := by
  rw [Finsupp.weight_eq_sum,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [u4,edgeWeight,indicator]

theorem Δ_u : IsWeightedHomogeneous u4 Δ 1 := wedge_degree (indicator 0) _ _ _
theorem Δ_v : IsWeightedHomogeneous v4 Δ 1 := wedge_degree (indicator 3) _ _ _
theorem V_u : IsWeightedHomogeneous u4 V 3 := cube_degree (indicator 0) _ _ _ _
theorem V_v : IsWeightedHomogeneous v4 V 0 := cube_degree (indicator 3) _ _ _ _

theorem cut4_last_x : cut4 (x 3) = 0 := by
  have h (i : Fin 3) : i.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last i
  simp [cut4,liftMatrix,h]

theorem cut4_last_y : cut4 (y 3) = 0 := by
  have h (i : Fin 3) : i.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last i
  simp [cut4,liftMatrix,h]

variable {d m k e : ℕ} {P : D}

theorem cut_weight (h : IsWeightedHomogeneous u4 P m) :
    IsWeightedHomogeneous uWeight (cut4 P) m := by
  refine weighted_map cut4 h ?_
  rintro (i | (i | i))
  · change IsWeightedHomogeneous _ (cut4 (x i)) (indicator 0 i)
    cases i using Fin.lastCases with
    | last => rw [show Fin.last 3 = 3 by rfl,cut4_last_x]; exact isWeightedHomogeneous_zero _ _ _
    | cast j =>
      rw [cut4_x]
      have he : indicator 0 j.castSucc = cost j := by simp [indicator,cost]
      rw [he]; exact isWeightedHomogeneous_X ℂ uWeight (.inl j)
  · change IsWeightedHomogeneous _ (cut4 (y i)) (indicator 0 i)
    cases i using Fin.lastCases with
    | last => rw [show Fin.last 3 = 3 by rfl,cut4_last_y]; exact isWeightedHomogeneous_zero _ _ _
    | cast j =>
      rw [cut4_y]
      have he : indicator 0 j.castSucc = cost j := by simp [indicator,cost]
      rw [he]; exact isWeightedHomogeneous_X ℂ uWeight (.inr (.inl j))
  · change IsWeightedHomogeneous _ (cut4 (z 4 i)) 0
    rw [cut4_z]; exact isWeightedHomogeneous_X ℂ uWeight (.inr (.inr i))

theorem restore (h : IsWeightedHomogeneous v4 P 0) : embed3 (cut4 P) = P := by
  change (embed3.comp cut4) P = AlgHom.id ℂ D P
  apply map_fixed_zero_weight _ _ h
  rintro (i | (i | i)) hi
  · change embed3 (cut4 (x i)) = x i
    cases i using Fin.lastCases with
    | last => exact False.elim (by norm_num [v4,edgeWeight,indicator,Fin.last] at hi)
    | cast j => rw [cut4_x,embed3_x]
  · change embed3 (cut4 (y i)) = y i
    cases i using Fin.lastCases with
    | last => exact False.elim (by norm_num [v4,edgeWeight,indicator,Fin.last] at hi)
    | cast j => rw [cut4_y,embed3_y]
  · change embed3 (cut4 (z 4 i)) = z 4 i
    rw [cut4_z,embed3_z]

def skewVar (a : ℂ) : EV 4 → D
  | .inl i => if i = 3 then x 3 + C a * x 0 else x i
  | .inr (.inl i) => if i = 3 then y 3 + C a * y 0 else y i
  | .inr (.inr i) => z 4 i

def skew (a : ℂ) : D →ₐ[ℂ] D := aeval (skewVar a)

@[simp] theorem skew_X (a : ℂ) (s : EV 4) : skew a (X s) = skewVar a s := aeval_X _ _
@[simp] theorem skew_x (a : ℂ) (i : Fin 4) :
    skew a (x i) = if i = 3 then x 3 + C a * x 0 else x i := skew_X _ _
@[simp] theorem skew_y (a : ℂ) (i : Fin 4) :
    skew a (y i) = if i = 3 then y 3 + C a * y 0 else y i := skew_X _ _
@[simp] theorem skew_z (a : ℂ) (i : Fin 2) : skew a (z 4 i) = z 4 i := skew_X _ _

@[simp] theorem skew_Δ (a : ℂ) : skew a Δ = Δ := by
  simp [Δ,wedge]; ring

@[simp] theorem skew_V (a : ℂ) : skew a V = V := by simp [V,cube]

def Fixed (P : D) : Prop := ∀ a : ℂ, skew a P = P

theorem zero_of_weight {σ : Type*} [Fintype σ] {w : σ → ℕ} {Q : Pol σ}
    (h : IsWeightedHomogeneous w Q (k+1)) (φ : Pol σ →ₐ[ℂ] ℂ)
    (hf : ∀ i, w i ≠ 0 → φ (X i) = 0) : φ Q = 0 := by
  rw [Q.as_sum,map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have he := h (mem_support_iff.mp hm)
  rw [Finsupp.weight_eq_sum] at he
  obtain ⟨i,hi,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he.trans_ne (Nat.succ_ne_zero k))
  rw [smul_eq_mul] at hn
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),map_mul,map_prod]
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero hi
  rw [map_pow,hf i (right_ne_zero_of_mul hn),zero_pow (left_ne_zero_of_mul hn)]

theorem Fixed.minor (h : Fixed P) (hv : IsWeightedHomogeneous v4 P (k+1)) : Δ ∣ P := by
  unfold Δ wedge x y
  apply minor_dvd (by decide) (by decide) (by decide) (by decide) (by decide)
  intro v h0 he
  let a := -v (.inl 3) / v (.inl 0)
  rw [← h a,← aeval_eq_eval,← AlgHom.comp_apply]
  apply zero_of_weight hv
  rintro (i | (i | i)) hi
  · have hi' : i = 3 := by simpa [v4,edgeWeight,indicator] using hi
    subst i
    simp [skewVar,x,a]
    field_simp
    ring
  · have hi' : i = 3 := by simpa [v4,edgeWeight,indicator] using hi
    subst i
    simp [skewVar,y,a]
    field_simp
    rw [mul_comm _ (v (.inl 0)),he,mul_comm (v (.inl 3)),add_neg_cancel,mul_zero]
  · exact (hi rfl).elim

theorem lift_fixed (P : D) (h : Good d P) (hu : IsWeightedHomogeneous u4 P m)
    (hv : IsWeightedHomogeneous v4 P k) (hs : Fixed P) (he : m+e ≤ d) :
    AffineLift (d+e) (V^e * P) := by
  induction k generalizing P m d with
  | zero =>
    have hg : Good d (cut4 P) := h.transform _
    have hl := (hg.lift_upto (cut_weight hu) he).affine
    rw [map_mul,map_pow,embed3_E,restore hv] at hl
    exact hl
  | succ k ih =>
    by_cases h0 : P = 0
    · rw [h0,mul_zero]; exact .zero _
    obtain ⟨Q,rfl⟩ := hs.minor hv
    obtain ⟨hm,hu'⟩ := weighted_quotient hu Δ_u h0
    obtain ⟨_,hv'⟩ := weighted_quotient hv Δ_v h0
    cases d with
    | zero => omega
    | succ d =>
      have hs' : Fixed Q := by
        intro a
        apply mul_left_cancel₀ Δ_ne
        rw [← skew_Δ a,← map_mul,hs,skew_Δ]
      have hq : Good d Q := h.cancel_wedge Δ_ne
      have hl := ih Q hq hu' hv' hs' (by omega)
      rw [show d+1+e = d+e+1 by omega,mul_comm Δ Q,← mul_assoc]
      exact hl.mul det_affine

end IsoComm.Three
