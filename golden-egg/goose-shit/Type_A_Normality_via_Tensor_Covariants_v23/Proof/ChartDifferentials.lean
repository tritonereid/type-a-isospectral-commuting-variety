import Proof.PrimeTangent
import Proof.TangentBound

/-!
# Differential identities of the simultaneous-conjugation chart

The two coordinate matrices commute. The traces of powers agree with the
power sums of the ordered eigenvalues, and the product of the corresponding
linear factors annihilates the matrix. These identities give a dimension
bound for the tangent directions along a prime denominator for which all
the second coordinates stay fixed.
-/

noncomputable section

open Matrix Module
namespace IsoComm.Tangent

variable {n : ℕ} {A B : Type*} [CommRing A] [CommRing B]

lemma spectral_map (f : A →+* B) (M : Mat n A) (l : List A) :
    f.mapMatrix (spectralProduct M l) = spectralProduct (f.mapMatrix M) (l.map f) := by
  induction l with
  | nil => simp [spectralProduct]
  | cons b l ih =>
    rw [spectralProduct, map_mul, map_sub, ih, List.map_cons, spectralProduct,
      smul_one_eq_diagonal, smul_one_eq_diagonal, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, diagonal_map (map_zero f)]

lemma spectral_diag (b : Fin n → A) (l : List A) :
    spectralProduct (diagonal b) l = diagonal (fun i => (l.map (fun x => b i - x)).prod) := by
  induction l with
  | nil => simp [spectralProduct]
  | cons x l ih =>
    rw [spectralProduct, smul_one_eq_diagonal, diagonal_sub, ih, diagonal_mul_diagonal]
    simp

lemma spectral_diagonalized (g : GL (Fin n) A) (b : Fin n → A) :
    spectralProduct (g.val * diagonal b * (g⁻¹).val) (List.ofFn b) = 0 := by
  have hz : spectralProduct (diagonal b) (List.ofFn b) = 0 := by
    rw [spectral_diag]
    have he (i : Fin n) : ((List.ofFn b).map (fun x => b i - x)).prod = 0 := by
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩, sub_self _⟩
    simp only [he, diagonal_zero]
  have hint : (g.val * diagonal b * (g⁻¹).val) * g.val = g.val * diagonal b := by
    rw [Matrix.mul_assoc, g.inv_mul, Matrix.mul_one]
  have he := spectralProduct_intertwines hint (List.ofFn b)
  have he' := congrArg (fun M => M * (g⁻¹).val) he
  simpa only [hz, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc, g.mul_inv,
    Matrix.mul_one] using he'

theorem spectrum_Y (n : ℕ) : spectralProduct (Ymat n) (List.ofFn eigB) = 0 := by
  ext i j p
  change ((value p).toRingHom.mapMatrix (spectralProduct (Ymat n) (List.ofFn eigB))) i j = _
  rw [spectral_map, List.map_ofFn]
  exact congrArg (fun M => M i j) (spectral_diagonalized p.1 p.2.2)

theorem trace_X (n m : ℕ) : ((Xmat n) ^ m).trace = ∑ i : Fin n, eigA i ^ m := by
  apply Subtype.ext
  funext p
  change value p (((Xmat n) ^ m).trace) = value p (∑ i : Fin n, eigA i ^ m)
  rw [AddMonoidHom.map_trace, ← AlgHom.mapMatrix_apply, map_pow,
    show (value p).mapMatrix (Xmat n) = x p from rfl, x, Units.conj_pow,
    diagonal_pow, trace_mul_cycle, p.1.inv_mul, one_mul, trace_diagonal, map_sum]
  simp only [map_pow]
  rfl

theorem commute_XY (n : ℕ) : Xmat n * Ymat n = Ymat n * Xmat n := by
  ext i j p
  change ((value p).mapMatrix (Xmat n * Ymat n)) i j =
    ((value p).mapMatrix (Ymat n * Xmat n)) i j
  rw [map_mul, map_mul, show (value p).mapMatrix (Xmat n) = x p from rfl,
    show (value p).mapMatrix (Ymat n) = y p from rfl]
  have he (a b : Fin n → ℂ) :
      (p.1.val * diagonal a * (p.1⁻¹).val) * (p.1.val * diagonal b * (p.1⁻¹).val) =
        p.1.val * diagonal (fun i => a i * b i) * (p.1⁻¹).val := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (p.1⁻¹).val,
      p.1.inv_mul, Matrix.mul_one, Matrix.mul_assoc _ (diagonal a), diagonal_mul_diagonal]
  rw [x, y, he, he, show (fun i => p.2.1 i * p.2.2 i) = (fun i => p.2.2 i * p.2.1 i)
    from funext fun i => mul_comm _ _]


lemma deriv_ext_zero {L : Type*} [AddCommGroup L] [Module ℂ L] [Module (Coord n) L]
    (D : Derivation ℂ (Coord n) L)
    (hX : (Xmat n).map D = 0) (hY : (Ymat n).map D = 0)
    (ha : ∀ i, D (eigA i) = 0) (hb : ∀ i, D (eigB i) = 0) : D = 0 := by
  ext ⟨f,hf⟩
  change f ∈ Algebra.adjoin ℂ (generators n) at hf
  change D (⟨f,hf⟩ : Coord n) = 0
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact congrArg (fun M => M i j) hX
    · exact congrArg (fun M => M i j) hY
    · exact ha i
    · exact hb i
  | algebraMap c => exact D.map_algebraMap c
  | add f g hf hg h₁ h₂ =>
    change D ((⟨f,hf⟩ : Coord n) + (⟨g,hg⟩ : Coord n)) = 0
    rw [map_add, h₁, h₂, zero_add]
  | mul f g hf hg h₁ h₂ =>
    change D ((⟨f,hf⟩ : Coord n) * (⟨g,hg⟩ : Coord n)) = 0
    rw [Derivation.leibniz, h₁, h₂, smul_zero, smul_zero, zero_add]

variable {L : Type*} [Field L] [Algebra ℂ L] [Algebra (Coord n) L]

/-- A tangent vector induced by a derivation of the residue field. -/
def FieldDirection (D : Derivation ℂ (Coord n) L) : Prop :=
  ∃ E : Derivation ℂ L L, ∀ x, E (algebraMap (Coord n) L x) = D x

lemma map_deriv (D : Derivation ℂ (Coord n) L) (E : Derivation ℂ L L)
    (hE : ∀ x, E (algebraMap (Coord n) L x) = D x)
    (M : Mat n (Coord n)) :
    ((algebraMap (Coord n) L).mapMatrix M).map E = M.map D := by
  ext i j
  exact hE _

lemma fieldDirection_zero [CharZero L] (D : Derivation ℂ (Coord n) L)
    (hD : FieldDirection D) (hX : (Xmat n).map D = 0) (hY : (Ymat n).map D = 0)
    (hb : ∀ i, D (eigB i) = 0) : D = 0 := by
  obtain ⟨E, hE⟩ := hD
  apply deriv_ext_zero D hX hY _ hb
  let q := algebraMap (Coord n) L
  have hm : (q.mapMatrix (Xmat n)).map E = 0 := (map_deriv D E hE _).trans hX
  have ht (m : ℕ) : ((q.mapMatrix (Xmat n)) ^ m).trace =
      ∑ i : Fin n, q (eigA i) ^ m := by
    rw [← map_pow, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, trace_X, map_sum]
    simp only [map_pow]
  intro i
  rw [← hE]
  exact eig_deriv_zero E _ _ hm ht i

lemma deriv_centralizer (D : Derivation ℂ (Coord n) L) (hY : (Ymat n).map D = 0) :
    (Xmat n).map D * (algebraMap (Coord n) L).mapMatrix (Ymat n) =
      (algebraMap (Coord n) L).mapMatrix (Ymat n) * (Xmat n).map D := by
  have he := congrArg (fun M => M.map D) (commute_XY n)
  change (Xmat n * Ymat n).map D = (Ymat n * Xmat n).map D at he
  rw [deriv_mul, deriv_mul, hY, zero_mul, mul_zero, add_zero, zero_add] at he
  exact he

lemma fieldDirection_trace_zero (D D' : Derivation ℂ (Coord n) L)
    (hY : (Ymat n).map D = 0) (hD' : FieldDirection D')
    (hb : ∀ i, D' (eigB i) = 0) :
    ((Xmat n).map D * (Ymat n).map D').trace = 0 := by
  obtain ⟨E,hE⟩ := hD'
  let q := algebraMap (Coord n) L
  have hm := congrArg q.mapMatrix (spectrum_Y n)
  rw [spectral_map, map_zero] at hm
  rw [← map_deriv D' E hE]
  refine trace_deriv_zero E _ ?_ _ _ hm (deriv_centralizer D hY)
  intro c hc
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact (hE _).trans (hb i)

variable {V : Type*} [AddCommGroup V] [Module L V]

def matrixDerivative (φ : V →ₗ[L] Derivation ℂ (Coord n) L) (M : Mat n (Coord n)) :
    V →ₗ[L] Mat n L where
  toFun v := M.map (φ v)
  map_add' v w := by ext i j; simp
  map_smul' r v := by ext i j; simp

/-- For fixed second coordinates, field derivations detected by the chart
have dimension at most n². -/
theorem rank_fixed_B [CharZero L] [FiniteDimensional L V]
    (φ : V →ₗ[L] Derivation ℂ (Coord n) L) (hφ : Function.Injective φ)
    (hD : ∀ v, FieldDirection (φ v)) (hb : ∀ v i, φ v (eigB i) = 0) :
    finrank L V ≤ n * n := by
  apply rank_of_trace_pairing (matrixDerivative φ (Xmat n)) (matrixDerivative φ (Ymat n))
  · intro v hY hX
    apply hφ
    rw [map_zero]
    exact fieldDirection_zero _ (hD v) hX hY (hb v)
  · intro v w hY
    exact fieldDirection_trace_zero (φ v) (φ w) hY (hD w) (hb w)

end IsoComm.Tangent
