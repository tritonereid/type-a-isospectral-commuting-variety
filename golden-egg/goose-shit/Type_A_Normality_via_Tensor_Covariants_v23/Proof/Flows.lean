import Proof.Action
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Group.Semiconj.Units

/-!
# Polynomial curves and derivations of the commuting chart

We build derivations directly on the coordinate ring. Equivariance under
elementary conjugations supplies the off-diagonal directions. Independently
moving either ordered list by a polynomial supplies the diagonal directions.
At an ordered diagonal pair with distinct entries a square minor of these
derivations is invertible, by Vandermonde.
-/

noncomputable section
open Matrix Polynomial

namespace IsoComm.Tangent

variable {n : ℕ}

abbrev Curve (n : ℕ) := ℂ → Param n → Param n

/-- The coefficient of t along the curve at each point is the function g. -/
def Velocity (u : Curve n) (f g : Param n → ℂ) : Prop :=
  ∀ p, ∃ q : ℂ[X], (∀ t, f (u t p) = q.eval t) ∧ q.coeff 1 = g p

variable {u : Curve n} {f g h k : Param n → ℂ}

lemma Velocity.unique (h₁ : Velocity u f g) (h₂ : Velocity u f h) : g = h := by
  funext p
  obtain ⟨q, hq, he⟩ := h₁ p
  obtain ⟨r, hr, hr'⟩ := h₂ p
  rw [← he, ← hr', Polynomial.funext fun t => (hq t).symm.trans (hr t)]

lemma Velocity.const (hu : ∀ t p, f (u t p) = f p) : Velocity u f 0 := by
  intro p
  exact ⟨C (f p), fun t => by rw [hu, eval_C], by simp⟩

lemma Velocity.affine (hu : ∀ t p, f (u t p) = f p + t * g p) : Velocity u f g := by
  intro p
  exact ⟨C (f p) + X * C (g p), fun t => by simp [hu]; ring, by simp⟩

lemma Velocity.quadratic (r : Param n → ℂ)
    (hu : ∀ t p, f (u t p) = f p + t * g p - t * (t * r p)) : Velocity u f g := by
  intro p
  refine ⟨C (f p) + X * C (g p) - X * (X * C (r p)), fun t => by simp [hu]; ring, ?_⟩
  simp [coeff_X_mul]

lemma Velocity.add (hf : Velocity u f g) (hh : Velocity u h k) :
    Velocity u (f + h) (g + k) := by
  intro p
  obtain ⟨q, hq, he⟩ := hf p
  obtain ⟨r, hr, hr'⟩ := hh p
  exact ⟨q + r, fun t => by simp [hq, hr], by simp [he, hr']⟩

lemma Velocity.smul (hf : Velocity u f g) (c : ℂ) : Velocity u (c • f) (c • g) := by
  intro p
  obtain ⟨q, hq, he⟩ := hf p
  exact ⟨C c * q, fun t => by simp [hq], by simp [he]⟩

lemma Velocity.mul (h₀ : ∀ p, u 0 p = p) (hf : Velocity u f g) (hh : Velocity u h k) :
    Velocity u (f * h) (f * k + h * g) := by
  intro p
  obtain ⟨q, hq, he⟩ := hf p
  obtain ⟨r, hr, hr'⟩ := hh p
  refine ⟨q * r, fun t => by simp [hq, hr], ?_⟩
  have eq : q.coeff 0 = f p := by rw [coeff_zero_eq_eval_zero, ← hq, h₀]
  have er : r.coeff 0 = h p := by rw [coeff_zero_eq_eval_zero, ← hr, h₀]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => q.coeff i * r.coeff j) 1]
  simp [Finset.sum_range_succ, he, hr', eq, er, mul_comm]

/-- A curve induces a derivation if the generators have velocities in the ring. -/
structure Good (u : Curve n) : Prop where
  base : ∀ p, u 0 p = p
  gen : ∀ f ∈ generators n, ∃ g : Coord n, Velocity u f g.val

lemma Good.all (hu : Good u) (f : Coord n) : ∃ g : Coord n, Velocity u f.val g.val := by
  obtain ⟨f, hf⟩ := f
  change ∃ g : Coord n, Velocity u f g.val
  change f ∈ Algebra.adjoin ℂ (generators n) at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf => exact hu.gen f hf
  | algebraMap c => exact ⟨0, Velocity.const fun _ _ => rfl⟩
  | add f h _ _ h₁ h₂ =>
    obtain ⟨g, hg⟩ := h₁
    obtain ⟨k, hk⟩ := h₂
    exact ⟨g + k, hg.add hk⟩
  | mul f h hf hh h₁ h₂ =>
    obtain ⟨g, hg⟩ := h₁
    obtain ⟨k, hk⟩ := h₂
    exact ⟨(⟨f, hf⟩ : Coord n) * k + (⟨h, hh⟩ : Coord n) * g, Velocity.mul hu.base hg hk⟩

abbrev Der (n : ℕ) := Derivation ℂ (Coord n) (Coord n)

def Good.der (hu : Good u) : Der n where
  toFun f := (hu.all f).choose
  map_add' f h := Subtype.ext <| (hu.all (f + h)).choose_spec.unique
    ((hu.all f).choose_spec.add (hu.all h).choose_spec)
  map_smul' c f := Subtype.ext <| (hu.all (c • f)).choose_spec.unique
    ((hu.all f).choose_spec.smul c)
  map_one_eq_zero' := Subtype.ext <| (hu.all 1).choose_spec.unique
    (Velocity.const fun _ _ => rfl)
  leibniz' f h := Subtype.ext <| (hu.all (f * h)).choose_spec.unique
    (Velocity.mul hu.base (hu.all f).choose_spec (hu.all h).choose_spec)

lemma Good.der_eq (hu : Good u) {f : Coord n} (hv : Velocity u f.val g) :
    (hu.der f).val = g :=
  (hu.all f).choose_spec.unique hv

/-- Move the two eigenvalue lists independently by power functions. -/
def vary (ca cb : ℂ) (m : ℕ) : Curve n := fun t p =>
  (p.1, p.2.1 + t • (ca • (p.2.1 ^ m)), p.2.2 + t • (cb • (p.2.2 ^ m)))

private lemma diagonal_variation (g : GL (Fin n) ℂ) (a : Fin n → ℂ)
    (c t : ℂ) (m : ℕ) :
    g.val * diagonal (a + t • (c • (a ^ m))) * (g⁻¹).val =
      g.val * diagonal a * (g⁻¹).val +
        t • (c • ((g.val * diagonal a * (g⁻¹).val) ^ m)) := by
  have hsum : diagonal (a + t • (c • (a ^ m))) = diagonal a + diagonal (t • (c • (a ^ m))) :=
    (diagonal_add a _).symm
  rw [Units.conj_pow, diagonal_pow, hsum, diagonal_smul, diagonal_smul,
    mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul, smul_mul_assoc, smul_mul_assoc]

variable (ca cb : ℂ) (m : ℕ) (i j : Fin n)

lemma vary_X : Velocity (vary ca cb m) (Xmat n i j).val (ca • (Xmat n ^ m) i j).val := by
  apply Velocity.affine
  intro t p
  change x (vary ca cb m t p) i j = x p i j + t * (ca * ((value p).mapMatrix (Xmat n ^ m) i j))
  rw [map_pow, show (value p).mapMatrix (Xmat n) = x p from rfl]
  exact congrArg (fun M => M i j) (diagonal_variation p.1 p.2.1 ca t m)

lemma vary_Y : Velocity (vary ca cb m) (Ymat n i j).val (cb • (Ymat n ^ m) i j).val := by
  apply Velocity.affine
  intro t p
  change y (vary ca cb m t p) i j = y p i j + t * (cb * ((value p).mapMatrix (Ymat n ^ m) i j))
  rw [map_pow, show (value p).mapMatrix (Ymat n) = y p from rfl]
  exact congrArg (fun M => M i j) (diagonal_variation p.1 p.2.2 cb t m)

lemma vary_A : Velocity (vary ca cb m) (eigA i).val (ca • (eigA i ^ m)).val :=
  Velocity.affine fun _ _ => rfl

lemma vary_B : Velocity (vary ca cb m) (eigB i).val (cb • (eigB i ^ m)).val :=
  Velocity.affine fun _ _ => rfl

theorem vary_good : Good (vary (n := n) ca cb m) where
  base p := by simp [vary]
  gen f hf := by
    rcases hf with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨_, vary_X ca cb m i j⟩
    · exact ⟨_, vary_Y ca cb m i j⟩
    · exact ⟨_, vary_A ca cb m i⟩
    · exact ⟨_, vary_B ca cb m i⟩

/-- The elementary conjugation with linear term Eᵢⱼ. -/
def conjugate (h : i ≠ j) : Curve n :=
  fun t p => move (GeneralLinearGroup.transvection i j h t)⁻¹ p

lemma conjugate_X (h : i ≠ j) (t : ℂ) (p : Param n) :
    x (conjugate i j h t p) = transvection i j t * x p * transvection i j (-t) := by
  rw [conjugate, x_move, inv_inv]
  rfl

lemma conjugate_Y (h : i ≠ j) (t : ℂ) (p : Param n) :
    y (conjugate i j h t p) = transvection i j t * y p * transvection i j (-t) := by
  rw [conjugate, y_move, inv_inv]
  rfl

def bracket (M : Matrix (Fin n) (Fin n) (Coord n)) :=
  single i j 1 * M - M * single i j 1

lemma value_bracket (M : Matrix (Fin n) (Fin n) (Coord n)) (p : Param n) :
    (value p).mapMatrix (bracket i j M) =
      single i j 1 * (value p).mapMatrix M - (value p).mapMatrix M * single i j 1 := by
  rw [bracket, map_sub, map_mul, map_mul]
  have he : (value p).mapMatrix (single i j 1) = single i j 1 := by
    ext k l
    simp [AlgHom.mapMatrix_apply, single_apply]
  rw [he]

lemma conjugate_velocity (h : i ≠ j) (M : Matrix (Fin n) (Fin n) (Coord n))
    (hM : ∀ t p, (value (conjugate i j h t p)).mapMatrix M =
      transvection i j t * (value p).mapMatrix M * transvection i j (-t))
    (k l : Fin n) : Velocity (conjugate i j h) (M k l).val (bracket i j M k l).val := by
  let E : Matrix (Fin n) (Fin n) ℂ := single i j 1
  apply Velocity.quadratic (fun p => (E * (value p).mapMatrix M * E) k l)
  intro t p
  change (value (conjugate i j h t p)).mapMatrix M k l =
    (value p).mapMatrix M k l + t * (value p).mapMatrix (bracket i j M) k l - _
  rw [hM, value_bracket]
  have he (c : ℂ) : transvection i j c = 1 + c • E := by
    simp [transvection, E]
  rw [he, he, add_mul, one_mul, mul_add, mul_one, add_mul]
  simp only [smul_mul_assoc, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, E]
  ring

theorem conjugate_good (h : i ≠ j) : Good (conjugate i j h) where
  base p := by
    have he : GeneralLinearGroup.transvection i j h (0 : ℂ) = 1 := by
      apply Units.ext
      exact transvection_zero i j
    simp [conjugate, he, move]
  gen f hf := by
    rcases hf with ⟨k, l, rfl⟩ | ⟨k, l, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨_, conjugate_velocity i j h (Xmat n) (conjugate_X i j h) k l⟩
    · exact ⟨_, conjugate_velocity i j h (Ymat n) (conjugate_Y i j h) k l⟩
    · exact ⟨0, Velocity.const fun _ _ => rfl⟩
    · exact ⟨0, Velocity.const fun _ _ => rfl⟩

/-- The parameter coordinates used to test independence of the derivations. -/
abbrev Index (n : ℕ) := (Fin n × Fin n) ⊕ Fin n

def axes : Index n → Coord n
  | .inl (i,j) => Ymat n i j
  | .inr i => eigA i

def directions : Index n → Der n
  | .inl (i,j) => if h : i = j then (vary_good 0 1 i.val).der else (conjugate_good i j h).der
  | .inr i => (vary_good 1 0 i.val).der

def jacobian {K A ι : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (d : ι → Derivation K A A) (c : ι → A) : Matrix ι ι A :=
  Matrix.of fun i j => d i (c j)

def diagPoint (b : Fin n → ℂ) : Param n := (1,b,b)

def test (b : Fin n → ℂ) : Matrix (Index n) (Index n) ℂ :=
  (value (diagPoint b)).mapMatrix (jacobian directions axes)

variable (b : Fin n → ℂ)

lemma test_vary_Y (k l : Fin n) :
    value (diagPoint b) ((vary_good ca cb m).der (Ymat n k l)) =
      cb * (diagonal (b ^ m)) k l := by
  change (((vary_good ca cb m).der (Ymat n k l)).val (diagPoint b)) = _
  rw [Good.der_eq _ (vary_Y ca cb m k l)]
  change cb * ((value (diagPoint b)).mapMatrix (Ymat n ^ m) k l) = _
  rw [map_pow, show (value (diagPoint b)).mapMatrix (Ymat n) = y (diagPoint b) from rfl]
  simp [diagPoint, y, diagonal_pow]

lemma test_vary_A (k : Fin n) :
    value (diagPoint b) ((vary_good ca cb m).der (eigA k)) = ca * b k ^ m := by
  change (((vary_good ca cb m).der (eigA k)).val (diagPoint b)) = _
  rw [Good.der_eq _ (vary_A ca cb m k)]
  rfl

lemma test_conj_Y (h : i ≠ j) (k l : Fin n) :
    value (diagPoint b) ((conjugate_good i j h).der (Ymat n k l)) =
      if k = i then (if l = j then b j - b i else 0) else 0 := by
  change (((conjugate_good i j h).der (Ymat n k l)).val (diagPoint b)) = _
  rw [Good.der_eq _ (conjugate_velocity i j h (Ymat n) (conjugate_Y i j h) k l)]
  change (value (diagPoint b)).mapMatrix (bracket i j (Ymat n)) k l = _
  rw [value_bracket, show (value (diagPoint b)).mapMatrix (Ymat n) = y (diagPoint b) from rfl]
  by_cases hk : k = i <;> by_cases hl : l = j <;>
    simp [diagPoint, y, mul_diagonal, single_apply, hk, hl, eq_comm] <;> grind

lemma test_conj_A (h : i ≠ j) (k : Fin n) :
    value (diagPoint b) ((conjugate_good i j h).der (eigA k)) = 0 := by
  change (((conjugate_good i j h).der (eigA k)).val (diagPoint b)) = _
  rw [Good.der_eq (conjugate_good i j h) (Velocity.const (f := (eigA k).val) fun _ _ => rfl)]
  rfl

lemma test_ne_zero (hb : Function.Injective b) : (test b).det ≠ 0 := by
  intro hz
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have he' (a : Index n) : (∑ k, ∑ l, value (diagPoint b) (directions a (Ymat n k l)) *
      v (.inl (k,l))) + ∑ k, value (diagPoint b) (directions a (eigA k)) * v (.inr k) = 0 := by
    have hi := congrFun he a
    rw [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type] at hi
    exact hi
  have ha : (fun k => v (.inr k)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hb
    intro i
    simpa [directions, test_vary_Y, test_vary_A, mul_comm] using he' (.inr i)
  have hd : (fun k => v (.inl (k,k))) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hb
    intro i
    simpa [directions, test_vary_Y, test_vary_A, diagonal_apply, ite_mul,
      mul_comm] using he' (.inl (i,i))
  apply hv
  funext a
  rcases a with ⟨i,j⟩ | k
  · by_cases h : i = j
    · subst j
      exact congrFun hd i
    · have ho : (b j - b i) * v (.inl (i,j)) = 0 := by
        simpa [directions, h, test_conj_Y, test_conj_A, ite_mul] using he' (.inl (i,j))
      exact (mul_eq_zero.mp ho).resolve_left (sub_ne_zero.mpr (hb.ne (Ne.symm h)))
  · exact congrFun ha k

/-- A square minor of size n²+n in the pairing between derivations and
coordinate differentials is nonzero. -/
theorem generic_minor (n : ℕ) : (jacobian (directions (n := n)) axes).det ≠ 0 := by
  let b : Fin n → ℂ := fun i => i.val
  have hb : Function.Injective b := fun _ _ h => Fin.ext (Nat.cast_injective h)
  intro hz
  apply test_ne_zero b hb
  exact ((value (diagPoint b)).toRingHom.map_det (jacobian (directions (n := n)) axes)).symm.trans
    ((congrArg (value (diagPoint b)) hz).trans (map_zero _))

end IsoComm.Tangent
