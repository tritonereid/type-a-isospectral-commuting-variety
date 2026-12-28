import Proof.RowExact

/-!
# Changes of rows with polynomial coefficients

Rows can be multiplied by a common polynomial in the local coordinates
xⱼ,yⱼ and by arbitrary polynomials in all the eigenvalues. The class of
these substitutions preserves the determinant span.
-/

noncomputable section
namespace IsoComm.Chart.Row
open MvPolynomial Matrix

variable {n r s d : ℕ}

/-- A finite sum of rows with coordinate decorations. -/
structure Packet (n r : ℕ) where
  ι : Type
  finite : Fintype ι
  index : ι → Fin r
  a : ι → ℕ
  b : ι → ℕ
  c : ι → PolyR n r
  gen : ∀ k, Generated 0 (c k)

attribute [instance] Packet.finite

def Packet.value (L : Packet n r) (j : Fin n) :=
  ∑ k : L.ι, L.c k * (v (L.index k) j * x j ^ L.a k * y j ^ L.b k)

def Decorated (F : Fin n → PolyR n r) : Prop := ∃ L : Packet n r, ∀ j, F j = L.value j

variable {F G : Fin n → PolyR n r}

theorem Decorated.row (i : Fin r) : Decorated (n := n) (v i) := by
  let L : Packet n r := ⟨Unit, inferInstance, fun _ => i, fun _ => 0, fun _ => 0,
    fun _ => 1, fun _ => .one⟩
  exact ⟨L, fun j => by simp [Packet.value, L]⟩

theorem Decorated.zero : Decorated (fun _ : Fin n => (0 : PolyR n r)) := by
  let L : Packet n r := ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim,
    Empty.elim, fun k => Empty.elim k⟩
  exact ⟨L, fun j => by simp [Packet.value, L]⟩

theorem Decorated.add (hf : Decorated F) (hg : Decorated G) :
    Decorated (fun j => F j + G j) := by
  obtain ⟨A,ha⟩ := hf
  obtain ⟨B,hb⟩ := hg
  let L : Packet n r := ⟨A.ι ⊕ B.ι, inferInstance, Sum.elim A.index B.index,
    Sum.elim A.a B.a, Sum.elim A.b B.b, Sum.elim A.c B.c,
    fun k => by cases k with | inl i => exact A.gen i | inr i => exact B.gen i⟩
  refine ⟨L, fun j => ?_⟩
  simp only [ha, hb, Packet.value, L, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem Decorated.coeff (c : Coeff n) (hf : Decorated F) :
    Decorated (fun j => includeCoeff r c * F j) := by
  obtain ⟨L,hL⟩ := hf
  let M : Packet n r := { L with
    c := fun k => includeCoeff r c * L.c k
    gen := fun k => (coeff_generated c).mul (L.gen k) }
  refine ⟨M, fun j => ?_⟩
  simp only [hL, M, Packet.value, Finset.mul_sum, mul_assoc]

theorem Decorated.neg (hf : Decorated F) : Decorated (fun j => -F j) := by
  simpa using hf.coeff (-1)

theorem Decorated.sub (hf : Decorated F) (hg : Decorated G) :
    Decorated (fun j => F j - G j) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Decorated.xmul (hf : Decorated F) : Decorated (fun j => x j * F j) := by
  obtain ⟨L,hL⟩ := hf
  let M : Packet n r := { L with a := fun k => L.a k + 1 }
  refine ⟨M, fun j => ?_⟩
  simp only [hL, M, Packet.value, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ]
  ring

theorem Decorated.ymul (hf : Decorated F) : Decorated (fun j => y j * F j) := by
  obtain ⟨L,hL⟩ := hf
  let M : Packet n r := { L with b := fun k => L.b k + 1 }
  refine ⟨M, fun j => ?_⟩
  simp only [hL, M, Packet.value, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ]
  ring

theorem decorated_det (f : Rows n r s) (hf : ∀ i, Decorated (f i))
    (rows : Fin n → Fin r) (a b : Fin n → ℕ) :
    Generated 1 (subst f (detTerm rows a b)) := by
  choose L hL using hf
  have h := Generated.det_sum (ι := fun i => (L (rows i)).ι)
    (fun i => (L (rows i)).index)
    (fun i k => (L (rows i)).a k + a i) (fun i k => (L (rows i)).b k + b i)
    (fun i => (L (rows i)).c) (fun i k => (L _).gen k)
  have hm : (subst f).mapMatrix (Matrix.of fun i j =>
      v (rows i) j * x j ^ a i * y j ^ b i) = Matrix.of fun i j =>
      ∑ k, (L (rows i)).c k *
      (v ((L (rows i)).index k) j * x j ^ ((L (rows i)).a k + a i) *
        y j ^ ((L (rows i)).b k + b i)) := by
    apply Matrix.ext
    intro i j
    simp only [AlgHom.mapMatrix_apply, map_apply, of_apply]
    rw [map_mul, map_mul, map_pow, map_pow, subst_v, subst_x, subst_y, hL,
      Packet.value, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add, pow_add]
    ring
  change Generated 1 (subst f (Matrix.of fun i j => v (rows i) j * x j ^ a i * y j ^ b i).det)
  rw [AlgHom.map_det, hm]
  exact h

theorem decorated_generated (f : Rows n r s) (hf : ∀ i, Decorated (f i))
    {P : PolyR n r} (hp : Generated d P) : Generated d (subst f P) := by
  induction hp with
  | zero => rw [map_zero]; exact .zero _
  | const => rw [subst, aeval_C, algebraMap_eq]; exact .const _
  | add _ _ h k => rw [map_add]; exact h.add k
  | x i _ h => rw [map_mul, subst_eig]; exact h.x i
  | y i _ h => rw [map_mul, subst_eig]; exact h.y i
  | det rows a b _ h => rw [map_mul]; exact h.mul (decorated_det f hf rows a b)

/-- A scalar for each column, given by one decorated polynomial expression. -/
def Multiplier (U : Fin n → Coeff n) : Prop :=
  ∀ ⦃r : ℕ⦄ ⦃F : Fin n → PolyR n r⦄, Decorated F →
    Decorated (fun j => includeCoeff r (U j) * F j)

variable {U V : Fin n → Coeff n}

lemma Multiplier.const (c : Coeff n) : Multiplier (fun _ => c) :=
  fun _ _ hf => hf.coeff c

lemma Multiplier.add (hu : Multiplier U) (hv : Multiplier V) :
    Multiplier (fun j => U j + V j) := by
  intro r F hf
  simpa only [map_add, add_mul] using (hu hf).add (hv hf)

lemma Multiplier.sub (hu : Multiplier U) (hv : Multiplier V) :
    Multiplier (fun j => U j - V j) := by
  intro r F hf
  simpa only [map_sub, sub_mul] using (hu hf).sub (hv hf)

lemma Multiplier.mul (hu : Multiplier U) (hv : Multiplier V) :
    Multiplier (fun j => U j * V j) := by
  intro r F hf
  simpa only [map_mul, mul_assoc] using hu (hv hf)

def first (j : Fin n) : Coeff n := X (.inl j)
def second (j : Fin n) : Coeff n := X (.inr j)

@[simp] lemma include_first (j : Fin n) : includeCoeff r (first j) = x j := rename_X _ _
@[simp] lemma include_second (j : Fin n) : includeCoeff r (second j) = y j := rename_X _ _

lemma mult_first (n : ℕ) : Multiplier (first (n := n)) := by
  intro r F hf
  simpa only [include_first] using hf.xmul

lemma mult_second (n : ℕ) : Multiplier (second (n := n)) := by
  intro r F hf
  simpa only [include_second] using hf.ymul

def line (t : Coeff n) (j : Fin n) : Coeff n := first j + t * second j

lemma mult_line (t : Coeff n) : Multiplier (line t) :=
  (mult_first n).add ((Multiplier.const t).mul (mult_second n))

/-- Divide a product by its local factor using only polynomial row operations.
The identity comes from the difference quotient at zero of the product of
the linear factors Uᵢ−T. -/
lemma Multiplier.cofactor (hu : Multiplier U) (s : Finset (Fin n)) :
    ∃ W : Fin n → Coeff n, Multiplier W ∧
      ∀ j, U j * W j = (∏ i ∈ s, U i) - ∏ i ∈ s, (U i - U j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, Multiplier.const 0, fun j => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨W,hw,he⟩ := ih
    refine ⟨_, (Multiplier.const (∏ k ∈ s, U k)).add
      (((Multiplier.const (U i)).sub hu).mul hw), fun j => ?_⟩
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_add, mul_left_comm (U j) _ (W j), he]
    ring

def denominator (t : Coeff n) : Coeff n := ∏ i, line t i

theorem inverse_line (t : Coeff n) :
    ∃ W : Fin n → Coeff n, Multiplier W ∧ ∀ j, line t j * W j = denominator t := by
  obtain ⟨W,hw,he⟩ := Multiplier.cofactor (U := line t) (mult_line t) Finset.univ
  refine ⟨W,hw,fun j => ?_⟩
  rw [he, Finset.prod_eq_zero (f := fun i => line t i - line t j) (Finset.mem_univ j) (sub_self _), sub_zero]
  rfl

end IsoComm.Chart.Row
