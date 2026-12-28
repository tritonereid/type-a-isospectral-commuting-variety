import Proof.Based

/-!
# Lifting a based determinant to one extra column

Insert a colour first, then translate the local y coordinate by the negative
of the new y coordinate. Expansion along the new column gives the prescribed
specialization and zero on all earlier colours.
-/

noncomputable section
namespace IsoComm.Chart
open MvPolynomial Matrix

variable {n r : ℕ}

def translateYVar (u : PolyR n r) : VarsR n r → PolyR n r
  | .inl p => X (.inl p)
  | .inr (.inl i) => X (.inr (.inl i))
  | .inr (.inr i) => X (.inr (.inr i)) + u

def translateY (u : PolyR n r) : PolyR n r →ₐ[ℂ] PolyR n r := aeval (translateYVar u)

@[simp] theorem translateY_X (u : PolyR n r) (s : VarsR n r) :
    translateY u (X s) = translateYVar u s := aeval_X _ _

theorem translateY_det {u : PolyR n r} (hu : Generated 0 u) (rows : Fin n → Fin r)
    (a b : Fin n → ℕ) : Generated 1 (translateY u (detTerm rows a b)) := by
  let c : ∀ i, Fin (b i + 1) → PolyR n r :=
    fun i k => u ^ (b i - k.val) * ((b i).choose k.val : PolyR n r)
  have hc (i) (k : Fin (b i + 1)) : Generated 0 (c i k) := by
    refine (hu.pow_zero (b i - k.val)).mul (e := 0) (Q := ((b i).choose k.val : PolyR n r)) ?_
    simpa using (Generated.const (n := n) (r := r) (((b i).choose k.val : ℕ) : ℂ))
  have he := Generated.det_sum (ι := fun i => Fin (b i + 1))
    (fun i _ => rows i) (fun i _ => a i) (fun _ k => k.val) c hc
  rw [detTerm, AlgHom.map_det]
  convert he using 2
  apply Matrix.ext
  intro i j
  simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, map_mul, map_pow, translateY_X,
    translateYVar, add_pow, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, c]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem Generated.translateY {d : ℕ} {u Q : PolyR n r} (h : Generated d Q)
    (hu : Generated 0 u) : Generated d (Chart.translateY u Q) := by
  induction h with
  | zero d => rw [_root_.map_zero]; exact .zero _
  | const c =>
    rw [show Chart.translateY u (C c) = C c from (Chart.translateY u).commutes c]
    exact .const _
  | add _ _ h k => rw [map_add]; exact h.add k
  | x i _ h => rw [map_mul, translateY_X]; exact h.x i
  | y i _ h => rw [map_mul, translateY_X]; exact h.mul ((Generated.varY i).add hu)
  | det rows a b _ h => rw [map_mul]; exact h.mul (translateY_det hu rows a b)

def shiftSlotVar : VarsR n r → VarsR (n+1) r
  | .inl (s,i) => .inl (s,i.succ)
  | .inr (.inl i) => .inr (.inl i.succ)
  | .inr (.inr i) => .inr (.inr i.succ)

def shiftSlots : PolyR n r →ₐ[ℂ] PolyR (n+1) r := rename shiftSlotVar

@[simp] theorem shiftSlots_X (s : VarsR n r) :
    shiftSlots (X s) = X (shiftSlotVar s) := rename_X _ _

theorem Generated.shiftSlots_zero {Q : PolyR n r} (h : Generated 0 Q) :
    Generated 0 (shiftSlots Q) := by
  apply h.map_zero
  · intro i; rw [shiftSlots_X]; exact Generated.varX i.succ
  · intro i; rw [shiftSlots_X]; exact Generated.varY i.succ

def atSlotVar (c : Fin r) (y₀ : PolyR n r) : VarsR (n+1) r → PolyR n r
  | .inl (s,j) => Fin.cases (motive := fun _ => PolyR n r)
      (if s = c then 1 else 0) (fun i => X (.inl (s,i))) j
  | .inr (.inl j) => Fin.cases (motive := fun _ => PolyR n r)
      0 (fun i => X (.inr (.inl i))) j
  | .inr (.inr j) => Fin.cases (motive := fun _ => PolyR n r)
      y₀ (fun i => X (.inr (.inr i))) j

def atSlot (c : Fin r) (y₀ : PolyR n r) : PolyR (n+1) r →ₐ[ℂ] PolyR n r :=
  aeval (atSlotVar c y₀)

@[simp] theorem atSlot_X (c : Fin r) (y₀ : PolyR n r) (s : VarsR (n+1) r) :
    atSlot c y₀ (X s) = atSlotVar c y₀ s := aeval_X _ _

def centeredSlot (c : Fin r) (y₀ : PolyR n r) : PolyR (n+1) r →ₐ[ℂ] PolyR n r :=
  (atSlot c y₀).comp (translateY (-X (.inr (.inr 0))))

theorem centeredSlot_shift (c : Fin r) (y₀ Q : PolyR n r) :
    centeredSlot c y₀ (shiftSlots Q) = translateY (-y₀) Q := by
  have he : (centeredSlot c y₀).comp shiftSlots = translateY (-y₀) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨s,j⟩ | (j | j)) <;>
      simp [AlgHom.comp_apply, centeredSlot, shiftSlotVar, translateYVar, atSlotVar]
  exact DFunLike.congr_fun he Q

def prependRow (c : Fin r) (rows : Fin n → Fin r) (a b : Fin n → ℕ) : PolyR (n+1) r :=
  detTerm (Fin.cases c rows) (Fin.cases 0 a) (Fin.cases 0 b)

theorem centeredSlot_det {c e : Fin r} (he : e ≤ c) (y₀ : PolyR n r)
    (rows : Fin n → Fin r) (a b : Fin n → ℕ) (h : ∀ i, rows i ∈ Set.Iic c → 0 < a i + b i) :
    centeredSlot e y₀ (prependRow c rows a b) =
      (if c = e then 1 else 0) * translateY (-y₀) (detTerm rows a b) := by
  rw [prependRow, detTerm, AlgHom.map_det, Matrix.det_succ_column_zero]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp only [Fin.val_zero, _root_.pow_zero, one_mul, Fin.succAbove_zero, detTerm, AlgHom.map_det]
    congr 1
    · simp [AlgHom.mapMatrix_apply, centeredSlot, translateYVar, atSlotVar]
    · congr 1
      apply Matrix.ext
      intro i j
      simp [AlgHom.mapMatrix_apply, centeredSlot, translateYVar, atSlotVar]
  · intro i _ hi
    cases i using Fin.cases with
    | zero => contradiction
    | succ i =>
      by_cases hrow : rows i = e
      · have hi' := h i (hrow.symm ▸ he : rows i ≤ c)
        have hz : 0 < a i ∨ 0 < b i := by omega
        rcases hz with ha | hb
        · simp [AlgHom.mapMatrix_apply, centeredSlot, translateYVar, atSlotVar, zero_pow ha.ne']
        · simp [AlgHom.mapMatrix_apply, centeredSlot, translateYVar, zero_pow hb.ne']
      · simp [AlgHom.mapMatrix_apply, centeredSlot, translateYVar, atSlotVar, hrow]

theorem Based.liftCentered {c : Fin r} {Q : PolyR n r} (h : Based (Set.Iic c) Q) :
    ∃ P : PolyR (n+1) r, Generated 1 P ∧
      ∀ e ≤ c, ∀ y₀, centeredSlot e y₀ P =
        (if c = e then 1 else 0) * translateY (-y₀) Q := by
  induction h with
  | zero => exact ⟨0,.zero _,fun _ _ _ => by simp⟩
  | add _ _ h k =>
    obtain ⟨P,hP,h⟩ := h
    obtain ⟨Q,hQ,k⟩ := k
    refine ⟨P + Q,hP.add hQ,fun e he y₀ => ?_⟩
    rw [map_add,h e he,k e he,map_add,mul_add]
  | smul a ha _ h =>
    obtain ⟨P,hP,h⟩ := h
    refine ⟨shiftSlots a * P,ha.shiftSlots_zero.mul hP,fun e he y₀ => ?_⟩
    rw [map_mul,centeredSlot_shift,h e he,map_mul,mul_left_comm]
  | det rows a b h =>
    exact ⟨prependRow c rows a b,.term _ _ _,fun e he y₀ => centeredSlot_det he y₀ rows a b h⟩

theorem Based.lift {c : Fin r} {Q : PolyR n r} (h : Based (Set.Iic c) Q) :
    ∃ P : PolyR (n+1) r, Generated 1 P ∧
      (∀ y₀ : PolyR n r, atSlot c y₀ P = translateY (-y₀) Q) ∧
      ∀ e < c, ∀ y₀ : PolyR n r, atSlot e y₀ P = 0 := by
  obtain ⟨P,hP,h⟩ := h.liftCentered
  refine ⟨translateY (-X (.inr (.inr 0))) P, hP.translateY (Generated.varY 0).neg, ?_, ?_⟩
  · intro y₀
    change centeredSlot c y₀ P = _
    simp [h c le_rfl y₀]
  · intro e he y₀
    change centeredSlot e y₀ P = _
    simp [h e he.le y₀, he.ne']

end IsoComm.Chart
