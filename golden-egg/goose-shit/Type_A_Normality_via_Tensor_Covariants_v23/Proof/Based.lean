import Proof.Generated

/-!
# Determinants with rows vanishing at the origin

Rows in the indicated set of colours must carry a positive power of a local
coordinate. A new such condition can be imposed by splitting a colour into its
two multiples by the coordinates and then substituting back.
-/

noncomputable section
namespace IsoComm.Chart
open MvPolynomial Matrix

variable {n r : ℕ}

/-- The span of determinants of decorated rows, where each row in a colour
belonging to S is required to vanish at the origin of the plane. -/
inductive Based (S : Set (Fin r)) : PolyR n r → Prop
  | zero : Based S 0
  | add {P Q : PolyR n r} : Based S P → Based S Q → Based S (P + Q)
  | smul {Q : PolyR n r} (c : PolyR n r) (hc : Generated 0 c) :
    Based S Q → Based S (c * Q)
  | det (rows : Fin n → Fin r) (a b : Fin n → ℕ) (h : ∀ i, rows i ∈ S → 0 < a i + b i) :
    Based S (detTerm rows a b)

variable {S T : Set (Fin r)} {P Q : PolyR n r}

theorem Based.csmul (c : ℂ) (h : Based S P) : Based S (c • P) := by
  rw [Algebra.smul_def]
  exact h.smul _ (Generated.const c)

theorem Based.neg (h : Based S P) : Based S (-P) := by simpa using h.csmul (-1)

theorem Based.sub (h : Based S P) (k : Based S Q) : Based S (P-Q) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem Based.sum {ι : Type*} {s : Finset ι} {f : ι → PolyR n r}
    (h : ∀ i ∈ s, Based S (f i)) : Based S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj =>
      h _ (Finset.mem_insert_of_mem hj))

theorem Based.mono (hst : S ⊆ T) (h : Based T Q) : Based S Q := by
  induction h with
  | zero => exact .zero
  | add _ _ h k => exact h.add k
  | smul c hc _ h => exact h.smul c hc
  | det rows a b h => exact .det _ _ _ fun i hi => h i (hst hi)

theorem Based.generated (h : Based S Q) : Generated 1 Q := by
  induction h with
  | zero => exact .zero _
  | add _ _ h k => exact h.add k
  | smul c hc _ h => exact hc.mul h
  | det rows a b _ => exact .term rows a b

theorem based_empty_iff : Based ∅ Q ↔ Generated 1 Q := by
  refine ⟨Based.generated, fun h => ?_⟩
  generalize hd : 1 = d at h
  induction h with
  | zero => exact .zero
  | const => contradiction
  | add _ _ h k => exact (h hd).add (k hd)
  | x i _ h => rw [mul_comm]; exact (h hd).smul _ (Generated.varX i)
  | y i _ h => rw [mul_comm]; exact (h hd).smul _ (Generated.varY i)
  | @det d P rows a b h _ =>
    have hd' : d = 0 := by omega
    subst d
    exact Based.smul P h (.det _ _ _ (by simp))

/-- Induction on the eigenvalue-polynomial coefficients. -/
@[elab_as_elim]
theorem Generated.zero_induction {motive : PolyR n r → Prop} (hQ : Generated 0 Q)
    (const : ∀ c, motive (C c)) (add : ∀ P Q, motive P → motive Q → motive (P + Q))
    (x : ∀ (P : PolyR n r) (i : Fin n), motive P → motive (P * X (.inr (.inl i))))
    (y : ∀ (P : PolyR n r) (i : Fin n), motive P → motive (P * X (.inr (.inr i)))) :
    motive Q := by
  generalize hd : 0 = d at hQ
  induction hQ with
  | zero => simpa using const 0
  | const c => exact const c
  | add _ _ h k => exact add _ _ (h hd) (k hd)
  | x i _ h => exact x _ i (h hd)
  | y i _ h => exact y _ i (h hd)
  | det => contradiction

theorem Generated.map_zero {m t : ℕ} (φ : PolyR n r →ₐ[ℂ] PolyR m t)
    (hx : ∀ i : Fin n, Generated 0 (φ (X (.inr (.inl i)))))
    (hy : ∀ i : Fin n, Generated 0 (φ (X (.inr (.inr i)))))
    (h : Generated 0 Q) : Generated 0 (φ Q) := by
  refine h.zero_induction (motive := fun P => Generated 0 (φ P)) ?_ ?_ ?_ ?_
  · intro c; rw [show φ (C c) = C c from φ.commutes c]; exact .const c
  · intro P Q h k; rw [map_add]; exact h.add k
  · intro P i h; rw [map_mul]; exact h.mul (hx i)
  · intro P i h; rw [map_mul]; exact h.mul (hy i)

def mergeVar (t : Fin r) : VarsR n (r+1) → PolyR n r
  | .inl (s,j) => Fin.lastCases (motive := fun _ => PolyR n r)
      (X (.inl (t,j)) * X (.inr (.inl j)))
      (fun i => if i = t then X (.inl (t,j)) * X (.inr (.inr j))
        else X (.inl (i,j))) s
  | .inr v => X (.inr v)

def merge (t : Fin r) : PolyR n (r+1) →ₐ[ℂ] PolyR n r := aeval (mergeVar t)

@[simp] theorem merge_X (t : Fin r) (s : VarsR n (r+1)) :
    merge t (X s) = mergeVar t s := aeval_X _ _

theorem Generated.merge_zero (t : Fin r) {P : PolyR n (r+1)} (h : Generated 0 P) :
    Generated 0 (merge t P) := by
  apply h.map_zero
  · intro i; rw [merge_X]; exact Generated.varX i
  · intro i; rw [merge_X]; exact Generated.varY i

def mergeRow (t : Fin r) : Fin (r+1) → Fin r :=
  Fin.lastCases (motive := fun _ => Fin r) t id

def mergeX (s : Fin (r+1)) (a : ℕ) : ℕ := if s = Fin.last r then a+1 else a

def mergeY (t : Fin r) (s : Fin (r+1)) (b : ℕ) : ℕ := if s = t.castSucc then b+1 else b

theorem merge_det (t : Fin r) (rows : Fin n → Fin (r+1)) (a b : Fin n → ℕ) :
    merge t (detTerm rows a b) = detTerm (mergeRow t ∘ rows)
      (fun i => mergeX (rows i) (a i)) (fun i => mergeY t (rows i) (b i)) := by
  rw [detTerm, AlgHom.map_det, detTerm]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, map_mul, map_pow,
    merge_X, Function.comp_apply]
  generalize rows i = s
  cases s using Fin.lastCases with
  | last => simp [mergeVar, mergeRow, mergeX, mergeY, Ne.symm (Fin.castSucc_ne_last t), pow_succ]; ring
  | cast k =>
    by_cases h : k = t <;>
      simp [mergeVar, mergeRow, mergeX, mergeY, h, pow_succ]
    ring

theorem Based.merge (t : Fin r) {P : PolyR n (r+1)}
    (h : Based (Fin.castSucc '' S) P) : Based (insert t S) (Chart.merge t P) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h k => rw [map_add]; exact h.add k
  | smul c hc _ h => rw [map_mul]; exact h.smul _ (hc.merge_zero t)
  | det rows a b h =>
    rw [merge_det]
    apply Based.det
    intro i
    have hi := h i
    simp only [Function.comp_apply]
    generalize rows i = s at *
    cases s using Fin.lastCases with
    | last => simp [mergeRow, mergeX]
    | cast k =>
      by_cases hk : k = t
      · simp [mergeRow, mergeY, hk]
      · simp [mergeRow, mergeX, mergeY, hk]
        intro h'
        have := hi ⟨k,h',rfl⟩
        omega

end IsoComm.Chart
