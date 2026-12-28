import Proof.Span
import Proof.Reduction

/-!
# Restriction of covariants to the ordered diagonal locus

A point of the normalization above a diagonal pair is fixed under its entire
centralizer. An integral equation gives only finitely many values for each
function. On the line from the identity to a centralizing invertible matrix
the function is rational, so it is constant. This works even at collisions.
-/

noncomputable section
open Matrix
namespace IsoComm
namespace Diag

variable {n m : ℕ}

def atPoint (p : Param n) : Norm n →ₐ[ℂ] ℂ := (value p).comp (specialize n)

theorem atPoint_base (p : Param n) (a : Coord n) :
    atPoint p (algebraMap (Coord n) (Norm n) a) = a.val (1,p.2) :=
  specialize_base a p

/-- The vector space of matrices centralizing the two diagonal matrices. -/
def Stabilizes (p : Param n) (M : Cov.Mat n ℂ) : Prop :=
  Commute M (Matrix.diagonal p.2.1) ∧ Commute M (Matrix.diagonal p.2.2)

theorem Stabilizes.line {p : Param n} {M : Cov.Mat n ℂ}
    (h : Stabilizes p M) (t : ℂ) : Stabilizes p (1 + t • (M - 1)) := by
  have aux (D : Cov.Mat n ℂ) (hD : Commute M D) : Commute (1 + t • (M - 1)) D := by
    show _ * D = D * _
    rw [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, hD.eq,
      one_mul, mul_one]
  exact ⟨aux _ h.1, aux _ h.2⟩

theorem Stabilizes.eval {p : Param n} {g : GL (Fin n) ℂ}
    (h : Stabilizes p g.val) (a : Coord n) :
    (actCoord g a).val (1,p.2) = a.val (1,p.2) := by
  have aux {D : Cov.Mat n ℂ} (hd : Commute g.val D) :
      (g⁻¹).val * D * g.val = D := by
    rw [mul_assoc, ← hd.eq, ← mul_assoc, Units.inv_mul, one_mul]
  rcases a with ⟨a,ha⟩
  change a (move g (1,p.2)) = a (1,p.2)
  change a ∈ Algebra.adjoin ℂ (generators n) at ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · simp only [move, x, Units.val_one, inv_one, inv_inv, one_mul, mul_one, aux h.1]
    · simp only [move, y, Units.val_one, inv_one, inv_inv, one_mul, mul_one, aux h.2]
    · rfl
    · rfl
  | algebraMap _ => rfl
  | add _ _ _ _ ha hb => rw [Pi.add_apply, Pi.add_apply, ha, hb]
  | mul _ _ _ _ ha hb => rw [Pi.mul_apply, Pi.mul_apply, ha, hb]

/-- Integrality gives a finite set containing every lift of the specialization. -/
theorem finite_values (p : Param n) (z : Norm n) :
    ∃ s : Finset ℂ, ∀ g : GL (Fin n) ℂ, Stabilizes p g.val →
      atPoint p (rho n g z) ∈ s := by
  classical
  have hi : IsIntegral (Coord n) z := IsIntegralClosure.isIntegral (A := ↥(Norm n))
    (↥(Coord n)) (Rat n) z
  obtain ⟨P,hP,hz⟩ := hi
  let φ := (value (1,p.2)).toRingHom
  refine ⟨(P.map φ).roots.toFinset, fun g hg => ?_⟩
  let ψ := ((atPoint p).comp (rho n g).toAlgHom).toRingHom
  have e : ψ.comp (algebraMap (Coord n) (Norm n)) = φ := by
    ext a
    change atPoint p (rho n g (algebraMap (Coord n) (Norm n) a)) = a.val (1,p.2)
    rw [rho_base, atPoint_base, hg.eval]
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP.map φ).ne_zero]
  change Polynomial.eval (ψ z) (P.map φ) = 0
  rw [Polynomial.eval_map, ← e, ← Polynomial.eval₂_map, Polynomial.eval₂_hom,
    Polynomial.eval_map, hz, map_zero]

/-- A rational function with finite image wherever defined, with nonzero
denominator at zero, is constant there. -/
private theorem finite_ratio (P D : Polynomial ℂ) (s : Finset ℂ)
    (hd : D.eval 0 ≠ 0)
    (h : ∀ t, D.eval t ≠ 0 → ∃ c ∈ s, P.eval t = D.eval t * c) :
    ∃ c : ℂ, ∀ t, P.eval t = D.eval t * c := by
  have he : D * ∏ c ∈ s, (P - D * Polynomial.C c) = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_zero]
    by_cases ht : D.eval t = 0
    · rw [ht, zero_mul]
    obtain ⟨c,hc,hpc⟩ := h t ht
    rw [Finset.prod_eq_zero hc, mul_zero]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hpc, sub_self]
  have hD : D ≠ 0 := by intro e; exact hd (by simp [e])
  obtain ⟨c,_,hc⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hD)
  refine ⟨c, fun t => ?_⟩
  rw [sub_eq_zero.mp hc, Polynomial.eval_mul, Polynomial.eval_C]

theorem Stabilizes.fixed {p : Param n} {g : GL (Fin n) ℂ}
    (h : Stabilizes p g.val) (z : Norm n) :
    atPoint p (rho n g z) = atPoint p z := by
  obtain ⟨r,F,hF,hf⟩ := rational_orbit z
  obtain ⟨P,hP⟩ := hF.on_line 1 (g.val - 1) (atPoint p).toLinearMap
  obtain ⟨d,hd⟩ := Cov.Regular.determinant.on_line 1 (g.val - 1) LinearMap.id
  simp only [LinearMap.id_apply] at hd
  have hv (t : ℂ) (u : GL (Fin n) ℂ) (hu : u.val = 1 + t • (g.val - 1)) :
      (P * d).eval t = (d ^ (r+1)).eval t * atPoint p (rho n u z) := by
    rw [Polynomial.eval_mul, hP, Polynomial.eval_pow, hd, ← hu, hf, map_smul,
      smul_eq_mul, pow_succ, mul_right_comm]
    rfl
  obtain ⟨s,hs⟩ := finite_values p z
  have hden : (d ^ (r+1)).eval 0 ≠ 0 := by simp [Polynomial.eval_pow, hd]
  obtain ⟨c,hc⟩ := finite_ratio (P * d) (d ^ (r+1)) s hden (by
    intro t ht
    have hne : (1 + t • (g.val - 1)).det ≠ 0 := by
      rw [Polynomial.eval_pow, hd] at ht
      exact fun e => ht (by rw [e, zero_pow (Nat.succ_ne_zero r)])
    let u := GeneralLinearGroup.mkOfDetNeZero _ hne
    exact ⟨_, hs u (h.line t), hv t u rfl⟩)
  have he (t : ℂ) (u : GL (Fin n) ℂ) (hu : u.val = 1 + t • (g.val - 1)) :
      atPoint p (rho n u z) = c := by
    have e := hc t
    rw [hv t u hu] at e
    exact mul_left_cancel₀ (by rw [Polynomial.eval_pow, hd, ← hu]; exact pow_ne_zero _ (det_ne u)) e
  have e0 := he 0 1 (by simp)
  rw [map_one, AlgEquiv.one_apply] at e0
  exact (he 1 g (by simp)).trans e0.symm

/-- The translates of the diagonal detect all functions in the normalization. -/
theorem eq_zero {z : Norm n}
    (h : ∀ (p : Param n) (g : GL (Fin n) ℂ), atPoint p (rho n g z) = 0) :
    z = 0 := by
  obtain ⟨a,b,hb,he⟩ := clear_norm z
  have ha : a = 0 := by
    apply Subtype.ext
    funext p
    let g := p.1⁻¹
    have hu := congrArg (fun t => atPoint p (rho n g t)) he
    simp only [map_mul, h, zero_mul, rho_base, atPoint_base] at hu
    change 0 = a.val (move g (1,p.2)) at hu
    rw [show move g (1,p.2) = p by simp [g, move]] at hu
    exact hu.symm
  rw [ha, map_zero] at he
  refine (mul_eq_zero.mp he).resolve_right fun e => hb ?_
  apply IsFractionRing.injective (Coord n) (Rat n)
  rw [map_zero]
  exact congrArg Subtype.val e

end Diag
end IsoComm
