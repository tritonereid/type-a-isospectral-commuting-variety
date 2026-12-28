import Proof.Antisym

/-!
# Multilinear interpolation by transposition and degree descent

Only a decomposition of polynomials fixed by the first transposition is
needed, and there is no homogeneity requirement on the three witnesses.
All extra homogeneous parts disappear by projecting to a single degree.
-/

noncomputable section
open MvPolynomial Equiv
namespace IsoComm.Chart.Signs

variable {n r : ℕ}

def Decomposition (n r : ℕ) : Prop :=
  ∀ P : PolyR (n+2) r, IsWeightedHomogeneous (columnWeight (n+2) r) P (fun _ => 1) →
    PairDivisible 1 P → permuteCols (swap (0 : Fin (n+2)) 1) P = P →
    ∃ A B C : PolyR (n+2) r,
      P = X (xVar 0) * A + X (xVar 1) * B + (X (yVar 1) - X (yVar 0)) * C ∧
      (IsWeightedHomogeneous (columnWeight (n+2) r) A (fun _ => 1) ∧ PairDivisible 1 A) ∧
      (IsWeightedHomogeneous (columnWeight (n+2) r) B (fun _ => 1) ∧ PairDivisible 1 B) ∧
      (IsWeightedHomogeneous (columnWeight (n+2) r) C (fun _ => 1) ∧ PairDivisible 1 C)

lemma component_X {σ : Type} (s : σ) (P : MvPolynomial σ ℂ) (k : ℕ) :
    homogeneousComponent (k+1) (X s * P) = X s * homogeneousComponent k P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add,map_add,map_add,mul_add,hP,hQ]
  | monomial m z =>
    rw [homogeneousComponent_of_mem ((isHomogeneous_X ℂ s).mul (isHomogeneous_monomial z rfl)),
      homogeneousComponent_of_mem (isHomogeneous_monomial z rfl)]
    simp only [Nat.add_comm 1, Nat.add_right_cancel_iff, mul_ite, mul_zero]

lemma component_zero_X {σ : Type} (s : σ) (P : MvPolynomial σ ℂ) :
    homogeneousComponent 0 (X s * P) = 0 := by
  rw [homogeneousComponent_zero,← constantCoeff_eq,map_mul,constantCoeff_X,zero_mul,map_zero]

lemma Good.project_weight {P : PolyR n r} (h : Good P) (k : ℕ) :
    IsWeightedHomogeneous (columnWeight n r) (homogeneousComponent k P) (fun _ => 1) := by
  intro m hm
  apply h.weight
  apply mem_support_iff.mp
  have hm' := mem_support_iff.mpr hm
  rw [support_homogeneousComponent] at hm'
  exact (Finset.mem_filter.mp hm').1

theorem projected (h : Decomposition n r) (k : ℕ) :
    ∀ P : PolyR (n+2) r, Good P → Generated 1 (homogeneousComponent k P) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro P hp
    apply generated_of_symmetric_add (a := 0) (b := 1) (by simp) _ (hp.project_weight k)
    intro σ
    let τ := swap (0 : Fin (n+2)) 1
    let Q := permuteCols σ P
    have hq := hp.perm σ
    have hr : Good (Q + permuteCols τ Q) := hq.add (hq.perm τ)
    have he : permuteCols τ (Q + permuteCols τ Q) = Q + permuteCols τ Q := by
      rw [map_add,← permuteCols_mul τ τ,show τ * τ = 1 by simp [τ],permuteCols_one]
      exact add_comm _ _
    obtain ⟨A,B,C,hh,hA,hB,hC⟩ := h _ hr.weight hr.pair he
    have perm (p : PolyR (n+2) r) (e : Perm (Fin (n+2))) :
        permuteCols e (homogeneousComponent k p) = homogeneousComponent k (permuteCols e p) :=
      rename_homogeneousComponent k p
    rw [perm,perm,← map_add]
    change Generated 1 (homogeneousComponent k (Q + permuteCols τ Q))
    rw [hh,sub_mul,map_add,map_add,map_sub]
    cases k with
    | zero =>
      simp only [component_zero_X,add_zero,sub_zero]
      exact .zero _
    | succ k =>
      simp only [component_X]
      have ha := ih k (Nat.lt_succ_self _) A ⟨hA.1,hA.2⟩
      have hb := ih k (Nat.lt_succ_self _) B ⟨hB.1,hB.2⟩
      have hc := ih k (Nat.lt_succ_self _) C ⟨hC.1,hC.2⟩
      exact ((Generated.varX 0 |>.mul ha).add (Generated.varX 1 |>.mul hb)).add
        ((Generated.varY 1 |>.mul hc).sub (Generated.varY 0 |>.mul hc))

theorem interpolation (h : Decomposition n r) : Interpolation (n+2) r 1 := by
  intro P hw hp
  rw [← sum_homogeneousComponent P]
  exact Generated.sum fun k _ => projected h k P ⟨hw,hp⟩

end IsoComm.Chart.Signs
