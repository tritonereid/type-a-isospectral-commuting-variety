import Proof.Invariant
import Proof.Cov

/-! Descent in tensor degree zero by specialization to the diagonal slice. -/
noncomputable section
open Matrix
namespace IsoComm

variable {n : ℕ}

def diagonalVar : Vars n → Coord n
  | .inl (i,j) => algebraMap ℂ (Coord n) ((1 : Matrix (Fin n) (Fin n) ℂ) i j)
  | .inr (.inl i) => eigA i
  | .inr (.inr i) => eigB i

def specialize (n : ℕ) : Norm n →ₐ[ℂ] Coord n :=
  (MvPolynomial.aeval diagonalVar).comp (normEmbed n)

lemma specialize_base (a : Coord n) (p : Param n) :
    value p (specialize n (algebraMap (Coord n) (Norm n) a)) = a.val (1,p.2) := by
  let q : Param n := (1,p.2)
  have he : (value p).comp (MvPolynomial.aeval diagonalVar) =
      (MvPolynomial.aeval (sample q) : Poly n →ₐ[ℂ] ℂ) := by
    ext v
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    rcases v with ⟨i,j⟩ | (i | i) <;> rfl
  unfold specialize
  rw [AlgHom.comp_apply, normEmbed_base, ← AlgHom.comp_apply, he]
  change MvPolynomial.eval (sample q) (Chart.rep a) = _
  rw [Chart.eval_rep]
  have hq : scaleParam q = q := by simp [scaleParam, q]
  rw [hq]

lemma clear_norm (z : Norm n) :
    ∃ a b : Coord n, b ≠ 0 ∧
    z * algebraMap (Coord n) (Norm n) b = algebraMap (Coord n) (Norm n) a := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (Coord n) z.val
  have hb' : algebraMap (Coord n) (Rat n) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  exact ⟨a,b,fun h => hb' (by rw [h,map_zero]),Subtype.ext ((eq_div_iff hb').mp he.symm)⟩

theorem invariant_specialize (z : Norm n) (hz : ∀ g, rho n g z = z) :
    algebraMap (Coord n) (Norm n) (specialize n z) = z := by
  obtain ⟨a,b,hb,he⟩ := clear_norm z
  have eq : specialize n z * b = a := by
    apply Subtype.ext
    funext p
    let g := p.1⁻¹
    have h := congrArg (rho n g) he
    rw [map_mul,hz,rho_base,rho_base] at h
    have hh := congrArg (fun u => value p (specialize n u)) h
    rw [map_mul,map_mul,specialize_base,specialize_base] at hh
    change value p (specialize n z) * b.val (move g (1,p.2)) = a.val (move g (1,p.2)) at hh
    rw [show move g (1,p.2) = p by simp [move,g]] at hh
    exact hh
  have hbn : algebraMap (Coord n) (Norm n) b ≠ 0 := by
    intro h
    apply hb
    apply IsFractionRing.injective (Coord n) (Rat n)
    rw [map_zero]
    exact congrArg Subtype.val h
  apply mul_right_cancel₀ hbn
  rw [← map_mul,eq,he]

theorem invariant_descent (n : ℕ) : Cov.InvariantDescent (rho n) (Coord n) :=
  fun z hz => ⟨specialize n z, invariant_specialize z hz⟩

end IsoComm
