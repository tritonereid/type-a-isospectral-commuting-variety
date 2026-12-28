import Proof.Fischer

/-!
# Algebraic orthogonal projection

Projection onto a graded subspace uses only its intersection with the finite
dimensional space of polynomials of at most the specified total degree.
-/

noncomputable section
namespace IsoComm.Fischer

open MvPolynomial
open scoped ComplexConjugate

variable {σ : Type*} [Fintype σ]

theorem residual_finite (s : Finset (Pol σ)) (P : Pol σ) :
    ∃ Q : Pol σ, P - Q ∈ Submodule.span ℂ (s : Set (Pol σ)) ∧
      ∀ R ∈ Submodule.span ℂ (s : Set (Pol σ)), form Q R = 0 := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty =>
    refine ⟨P,by simp, ?_⟩
    simp
  | @insert R s _ ih =>
    let W := Submodule.span ℂ (s : Set (Pol σ))
    obtain ⟨Q,hQ,h⟩ := ih P
    obtain ⟨S,hS,k⟩ := ih R
    have e : form S R = form S S := sub_eq_zero.mp (by rw [← sub_right]; exact k _ hS)
    let c := form Q R / form S R
    have ce : form Q R = c * form S R := by
      by_cases he : form S R = 0
      · have h0 := definite (e ▸ he : form S S = 0)
        rw [he,mul_zero]
        exact h R (by simpa [h0] using hS)
      · exact (div_mul_cancel₀ _ he).symm
    rw [Finset.coe_insert]
    refine ⟨Q - c • S, ?_, ?_⟩
    · apply Submodule.mem_span_insert.mpr
      refine ⟨c, (P-Q) - c • (R-S), W.sub_mem hQ (W.smul_mem _ hS), ?_⟩
      rw [smul_sub]
      abel
    · intro U hU
      obtain ⟨a,Z,hZ,rfl⟩ := Submodule.mem_span_insert.mp hU
      rw [add_right, smul_right, sub_left, sub_left, smul_left, smul_left, ← ce,
        h Z hZ, k Z hZ]
      simp

omit [Fintype σ] in
def trim (T : ℕ) (P : Pol σ) : Pol σ :=
  ∑ i ∈ Finset.range (T+1), weightedHomogeneousComponent (fun _ => 1) i P

omit [Fintype σ] in
theorem coeff_trim (T : ℕ) (P : Pol σ) (m : σ →₀ ℕ) :
    (trim T P).coeff m = if (m.sum fun _ e => e) ≤ T then P.coeff m else 0 := by
  classical
  rw [trim, coeff_sum]
  simp only [coeff_weightedHomogeneousComponent, Finset.sum_ite_eq, Finset.mem_range,
    Nat.lt_succ_iff, ← Finsupp.degree_eq_weight_one]
  rfl

omit [Fintype σ] in
theorem trim_bounded (T : ℕ) (P : Pol σ) : trim T P ∈ restrictTotalDegree σ ℂ T := by
  rw [mem_restrictTotalDegree, totalDegree, Finset.sup_le_iff]
  intro m hm
  by_contra hn
  exact mem_support_iff.mp hm (by rw [coeff_trim, ite_eq_right hn])

theorem form_trim (T : ℕ) {P : Pol σ} (hP : P ∈ restrictTotalDegree σ ℂ T) (Q : Pol σ) :
    form P (trim T Q) = form P Q := by
  apply Finset.sum_congr rfl
  intro m hm
  rw [coeff_trim,ite_eq_left ((le_totalDegree hm).trans ((mem_restrictTotalDegree _ _ _).mp hP))]

theorem residual (W : Submodule ℂ (Pol σ))
    (hg : ∀ i, ∀ R ∈ W, weightedHomogeneousComponent (fun _ => 1) i R ∈ W) (P : Pol σ) :
    ∃ Q : Pol σ, P - Q ∈ W ∧ ∀ R ∈ W, form Q R = 0 := by
  let T := P.totalDegree
  let U := restrictTotalDegree σ ℂ T
  have hfin : Module.Finite ℂ (W ⊓ U : Submodule ℂ (Pol σ)) :=
    Module.Finite.of_injective (Submodule.inclusion (inf_le_right (a := W) (b := U)))
      (Submodule.inclusion_injective _)
  obtain ⟨s,hs⟩ := Module.Finite.iff_fg.mp hfin
  obtain ⟨Q,hQ,h⟩ := residual_finite s P
  rw [hs] at hQ h
  have hP : P ∈ U := (mem_restrictTotalDegree _ _ _).mpr le_rfl
  have hQU : Q ∈ U := by simpa using U.sub_mem hP hQ.2
  refine ⟨Q,hQ.1,fun R hR => ?_⟩
  rw [← form_trim T hQU]
  exact h _ ⟨W.sum_mem fun i _ => hg i R hR, trim_bounded _ _⟩

theorem residual_of_pred (G : Pol σ → Prop) (hz : G 0)
    (ha : ∀ {P Q}, G P → G Q → G (P + Q)) (hs : ∀ c : ℂ, ∀ {P}, G P → G (c • P))
    (hg : ∀ i, ∀ R, G R → G (weightedHomogeneousComponent (fun _ => 1) i R)) (P : Pol σ) :
    ∃ Q : Pol σ, G (P-Q) ∧ ∀ R, G R → form Q R = 0 :=
  residual { carrier := {P | G P}, zero_mem' := hz, add_mem' := ha, smul_mem' := hs } hg P

end IsoComm.Fischer
