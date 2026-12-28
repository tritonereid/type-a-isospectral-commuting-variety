import Proof.Cov
import Proof.Polar

/-!
# Matrix coefficients span a rational representation with trivial central action

The proof uses polynomial coordinates and polarization, in place of a decomposition
into simple representations. Clear a power of the determinant in an orbit map.
The degree `n*r` polarization has a determinant twist. Pair it with the polarization
of `det^r` to obtain genuine tensor covariants. Evaluation at the identity then
recovers the given vector.
-/

noncomputable section
open Matrix
namespace IsoComm.Cov

abbrev Mat (n : ℕ) (k : Type*) := Matrix (Fin n) (Fin n) k

variable {n m : ℕ} {k N : Type*} [Field k] [CommRing N] [Algebra k N]
variable {W : Type*} [AddCommGroup W] [Module k W]

namespace Regular

theorem matrix_poly (P : MvPolynomial (Fin n × Fin n) k) :
    Regular k (fun g : Mat n k => MvPolynomial.eval (fun ij => g ij.1 ij.2) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact const _
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hP.mul (linear (Matrix.entryLinearMap k k i.1 i.2))

private theorem eval_mvX (g : Mat n k) :
    (MvPolynomial.eval (fun ij : Fin n × Fin n => g ij.1 ij.2)).mapMatrix
      (Matrix.mvPolynomialX (Fin n) (Fin n) k) = g := by
  ext i j
  simp [RingHom.mapMatrix_apply]

theorem determinant : Regular k (fun g : Mat n k => g.det) := by
  simpa only [RingHom.map_det, eval_mvX] using
    matrix_poly (Matrix.mvPolynomialX (Fin n) (Fin n) k).det

theorem adjugate (i j : Fin n) : Regular k (fun g : Mat n k => g.adjugate i j) := by
  have e (g : Mat n k) :
      MvPolynomial.eval (fun ij : Fin n × Fin n => g ij.1 ij.2)
        ((Matrix.mvPolynomialX (Fin n) (Fin n) k).adjugate i j) = g.adjugate i j := by
    change (MvPolynomial.eval (fun ij : Fin n × Fin n => g ij.1 ij.2)).mapMatrix
      (Matrix.mvPolynomialX (Fin n) (Fin n) k).adjugate i j = _
    rw [RingHom.map_adjugate, eval_mvX]
  simpa only [e] using matrix_poly ((Matrix.mvPolynomialX (Fin n) (Fin n) k).adjugate i j)

/-- Zariski density via the line from the identity to any matrix. -/
theorem ext_GL [Infinite k] {F G : Mat n k → W} (hF : Regular k F) (hG : Regular k G)
    (h : ∀ g : GL (Fin n) k, F g.val = G g.val) : ∀ M, F M = G M := by
  intro M
  refine dual_ext (k := k) fun l => ?_
  obtain ⟨p,hp⟩ := hF.on_line 1 (M - 1) l
  obtain ⟨q,hq⟩ := hG.on_line 1 (M - 1) l
  obtain ⟨d,hd⟩ := determinant.on_line 1 (M - 1) LinearMap.id
  simp only [LinearMap.id_apply] at hd
  have hd₀ : d ≠ 0 := by
    intro e
    have h₀ := hd 0
    simp [e] at h₀
  have hpq : p = q := by
    apply mul_left_cancel₀ hd₀
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul, Polynomial.eval_mul, hp, hq, hd]
    by_cases e : (1 + t • (M - 1)).det = 0
    · simp [e]
    · rw [show F (1 + t • (M - 1)) = G (1 + t • (M - 1)) from
        h (GeneralLinearGroup.mkOfDetNeZero _ e)]
  have he := (hp 1).symm.trans ((congrArg (Polynomial.eval 1) hpq).trans (hq 1))
  simpa [add_comm] using he

end Regular

/-- An orbit function with determinant as its only possible denominator. -/
def Rational (u : GL (Fin n) k → W) : Prop :=
  ∃ (r : ℕ) (F : Mat n k → W), Regular k F ∧
    ∀ g : GL (Fin n) k, F g.val = g.val.det ^ r • u g

namespace Rational

theorem of_regular {F : Mat n k → W} (h : Regular k F) :
    Rational (fun g : GL (Fin n) k => F g.val) :=
  ⟨0, F, h, fun g => by rw [pow_zero, one_smul]⟩

theorem const (z : W) : Rational (fun _ : GL (Fin n) k => z) :=
  of_regular (Regular.const z)

theorem add {u v : GL (Fin n) k → W} (hu : Rational u) (hv : Rational v) :
    Rational (fun g => u g + v g) := by
  obtain ⟨a,F,hF,hf⟩ := hu
  obtain ⟨b,G,hG,hg⟩ := hv
  refine ⟨a+b, _, ((Regular.determinant.pow b).smul hF).add
    ((Regular.determinant.pow a).smul hG), fun g => ?_⟩
  rw [hf, hg, smul_smul, smul_smul, mul_comm (g.val.det ^ b), pow_add, smul_add]

theorem mul {u v : GL (Fin n) k → N} (hu : Rational u) (hv : Rational v) :
    Rational (fun g => u g * v g) := by
  obtain ⟨a,F,hF,hf⟩ := hu
  obtain ⟨b,G,hG,hg⟩ := hv
  refine ⟨a+b, _, hF.mul hG, fun g => ?_⟩
  rw [hf, hg, smul_mul_smul_comm, pow_add]

theorem post {V : Type*} [AddCommGroup V] [Module k V]
    {u : GL (Fin n) k → W} (hu : Rational u) (l : W →ₗ[k] V) :
    Rational (fun g => l (u g)) := by
  obtain ⟨a,F,hF,hf⟩ := hu
  exact ⟨a, _, hF.post l, fun g => by rw [hf, map_smul]⟩

theorem of_embed {V : Type*} [AddCommGroup V] [Module k V]
    (l : W →ₗ[k] V) (hl : Function.Injective l) {u : GL (Fin n) k → W}
    (hu : Rational (fun g => l (u g))) : Rational u := by
  obtain ⟨p,hp⟩ := l.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hl)
  have he (w : W) : p (l w) = w := LinearMap.congr_fun hp w
  simpa only [he] using hu.post p

end Rational

/-- Scalar matrices act trivially for conjugation. -/
def CenterFixed (ρ : Action n k N) : Prop :=
  ∀ (g : GL (Fin n) k) (t : k), g.val = t • (1 : Mat n k) → ∀ f, ρ g f = f

variable {ρ : Action n k N} {r : ℕ} {F : Mat n k → N} {f : N}

theorem orbit_law [Infinite k] (hF : Regular k F)
    (hu : ∀ g : GL (Fin n) k, F g.val = g.val.det ^ r • ρ g f)
    (g : GL (Fin n) k) (M : Mat n k) :
    F (g.val * M) = g.val.det ^ r • ρ g (F M) := by
  apply Regular.ext_GL (hF.pre (LinearMap.mulLeft k g.val))
    (hF.post (g.val.det ^ r • (ρ g).toLinearMap)) _ M
  intro h
  change F (g * h).val = g.val.det ^ r • ρ g (F h.val)
  rw [hu, hu, Units.val_mul, det_mul, mul_pow, map_mul, AlgEquiv.mul_apply,
    map_smul, smul_smul]

theorem orbit_scalar [Infinite k] (hF : Regular k F)
    (hu : ∀ g : GL (Fin n) k, F g.val = g.val.det ^ r • ρ g f)
    (hc : CenterFixed ρ) (t : k) : F (t • (1 : Mat n k)) = t ^ (n * r) • f := by
  refine dual_ext (k := k) fun l => ?_
  obtain ⟨p,hp⟩ := hF.on_line 0 1 l
  simp only [zero_add] at hp
  have he : p = Polynomial.X ^ (n*r) * Polynomial.C (l f) := by
    apply mul_left_cancel₀ Polynomial.X_ne_zero
    apply Polynomial.funext
    intro s
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, hp]
    by_cases hs : s = 0
    · simp [hs]
    · have hdet : (s • (1 : Mat n k)).det ≠ 0 := by simp [hs]
      let g := GeneralLinearGroup.mkOfDetNeZero _ hdet
      have hg := hu g
      rw [hc g s rfl] at hg
      change F (s • (1 : Mat n k)) = (s • (1 : Mat n k)).det ^ r • f at hg
      simp [hg, pow_mul]
  rw [← hp, he, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, map_smul, smul_eq_mul]



/-- Coefficients of a polarized form in matrix-unit coordinates. -/
def values (Q : (Fin m → Mat n k) →ₘₗ[k] W) (c w : Word n m) : W :=
  Q (fun i => Matrix.single (w i) (c i) 1)

theorem diag_eq_sum (Q : (Fin m → Mat n k) →ₘₗ[k] W) :
    Q (fun _ => 1) = ∑ w, values Q w w := by
  simpa only [Matrix.sum_single_one, values] using
    Q.map_sum (fun _ : Fin m => fun j : Fin n => Matrix.single j j (1 : k))

private theorem mul_unit (M : Mat n k) (i j : Fin n) :
    M * Matrix.single i j 1 = ∑ a, M a i • Matrix.single a j 1 := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases h : b = j
  · subst b
    rw [Matrix.mul_single_apply_same]
    simp [Matrix.single_apply]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h]
    simp [Ne.symm h]

theorem values_law (Q : (Fin m → Mat n k) →ₘₗ[k] W)
    (M : Mat n k) (L : W →ₗ[k] W)
    (h : ∀ x, Q (fun j => M * x j) = L (Q x)) (c w : Word n m) :
    (∑ v, power M m v w • values Q c v) = L (values Q c w) := by
  unfold values
  rw [← h]
  simp only [mul_unit]
  rw [Q.map_sum (fun i => fun a : Fin n => M a (w i) • Matrix.single a (c i) 1)]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact (Q.map_smul_univ (fun i => M (v i) (w i))
    (fun i => Matrix.single (v i) (c i) 1)).symm

/-- A nonzero vector of determinant weight `r`, constructed by polarizing
the determinant power. This avoids choosing orientations of individual blocks. -/
theorem exists_det_tensor [Infinite k] [CharZero k] (n r : ℕ) :
    ∃ (Ω : Word n (n*r) → k) (b : Word n (n*r)), Ω b ≠ 0 ∧
      ∀ (M : Mat n k) (v : Word n (n*r)),
        (∑ u, power M (n*r) v u * Ω u) = M.det ^ r * Ω v := by
  obtain ⟨Q,hQ⟩ := Polar.exists_form (n*r)
    ((Regular.determinant (k := k) (n := n)).pow r)
  have hdiag : Q (fun _ => 1) ≠ 0 := by
    have hs := hQ.diag (x := 1) (z := 1) (fun t => by simp [pow_mul])
    rw [hs, smul_eq_mul, mul_one]
    exact Polar.extract_pow_ne_zero
  rw [diag_eq_sum] at hdiag
  obtain ⟨b,_,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdiag
  refine ⟨values Q b, b, hb, fun M v => ?_⟩
  let L : k →ₗ[k] k := M.det ^ r • LinearMap.id
  have hc : ∀ y : Mat n k, (Mᵀ * y).det ^ r = L (y.det ^ r) :=
    fun y => by simp only [det_mul, det_transpose, mul_pow, L, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul]
  exact values_law Q Mᵀ L (hQ.natural (LinearMap.mulLeft k Mᵀ) L hc) b v

theorem power_base (M : Mat n k) (m : ℕ) (v w : Word n m) :
    power ((algebraMap k N).mapMatrix M) m v w =
      algebraMap k N (power M m v w) := by
  simp only [power_apply, map_prod, RingHom.mapMatrix_apply, Matrix.map_apply]

/-- Pair a determinant-weight vector with a coefficient family carrying the
matching twist. Their outer product is an actual covariant. -/
theorem outer_mem (Ω : Word n m → k) (q : Word n m → N)
    (hΩ : ∀ (M : Mat n k) (v : Word n m),
      (∑ u, power M m v u * Ω u) = M.det ^ r * Ω v)
    (hq : ∀ (g : GL (Fin n) k) (w : Word n m),
      (∑ u, power g.val m u w • q u) = g.val.det ^ r • ρ g (q w)) :
    Matrix.of (fun v w => Ω v • q w) ∈ space ρ m := by
  intro g
  ext v w
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [power_base, AlgEquiv.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_smul]
  calc
    _ = (∑ u, power g.val m v u * Ω u) • ρ g (q w) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Algebra.smul_def, smul_smul]
    _ = Ω v • (∑ u, power g.val m u w • q u) := by
      rw [hΩ, hq, smul_smul, mul_comm]
    _ = _ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_comm, ← Algebra.smul_def, smul_comm]

/-- Every vector with rational orbit and trivial scalar action is a linear
combination of entries of tensor covariants. -/
theorem mem_span_of_rational [Infinite k] [CharZero k] (hc : CenterFixed ρ)
    (hu : Rational (fun g => ρ g f)) : f ∈ Submodule.span k (entries ρ) := by
  obtain ⟨r,F,hF,hf⟩ := hu
  obtain ⟨Q,hQ⟩ := Polar.exists_form (n*r) hF
  obtain ⟨Ω,b,hb,hΩ⟩ := exists_det_tensor (k := k) n r
  have hcoef (c : Word n (n*r)) : values Q c c ∈ Submodule.span k (entries ρ) := by
    have hq (g : GL (Fin n) k) (w : Word n (n*r)) :
        (∑ u, power g.val (n*r) u w • values Q c u) =
          g.val.det ^ r • ρ g (values Q c w) := by
      let L := g.val.det ^ r • (ρ g).toLinearMap
      exact values_law Q g.val L
        (hQ.natural (LinearMap.mulLeft k g.val) L (orbit_law hF hf g)) c w
    have hT := outer_mem Ω (values Q c) hΩ hq
    have hmem : Ω b • values Q c c ∈ entries ρ := ⟨n*r, ⟨_,hT⟩, b, c, rfl⟩
    exact (Submodule.smul_mem_iff _ hb).mp (Submodule.subset_span hmem)
  have he := hQ.diag (orbit_scalar hF hf hc)
  rw [diag_eq_sum] at he
  apply (Submodule.smul_mem_iff _ (Polar.extract_pow_ne_zero (k := k) (m := n*r))).mp
  rw [← he]
  exact Submodule.sum_mem _ fun c _ => hcoef c

theorem entrySpanning_of_rational [Infinite k] [CharZero k] (hc : CenterFixed ρ)
    (hu : ∀ z : N, Rational (fun g => ρ g z)) : EntrySpanning ρ :=
  top_unique fun z _ => mem_span_of_rational hc (hu z)

end IsoComm.Cov
