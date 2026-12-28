import Proof.Based

/-!
# Relabelling colours and slots of based determinants
-/

noncomputable section
namespace IsoComm.Chart
open MvPolynomial Matrix

variable {n r : ℕ} {S : Set (Fin r)} {Q : PolyR n r}

def permuteRowsVar (e : Equiv.Perm (Fin r)) : VarsR n r → VarsR n r
  | .inl (a,j) => .inl (e a,j)
  | .inr v => .inr v

def permuteRows (e : Equiv.Perm (Fin r)) : PolyR n r →ₐ[ℂ] PolyR n r :=
  rename (permuteRowsVar e)

@[simp] theorem permuteRows_X (e : Equiv.Perm (Fin r)) (s : VarsR n r) :
    permuteRows e (X s) = X (permuteRowsVar e s) := rename_X _ _

theorem permuteRows_det (e : Equiv.Perm (Fin r)) (rows : Fin n → Fin r) (a b : Fin n → ℕ) :
    permuteRows e (detTerm rows a b) = detTerm (e ∘ rows) a b := by
  rw [detTerm, AlgHom.map_det, detTerm]
  congr 1
  apply Matrix.ext
  intro i j
  simp [AlgHom.mapMatrix_apply, permuteRowsVar]

theorem Based.permuteRows (e : Equiv.Perm (Fin r)) (h : Based S Q) :
    Based (e '' S) (Chart.permuteRows e Q) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h k => rw [map_add]; exact h.add k
  | smul c hc _ h =>
    rw [map_mul]
    refine h.smul _ (hc.map_zero _ ?_ ?_)
    · intro i; rw [permuteRows_X]; exact Generated.varX i
    · intro i; rw [permuteRows_X]; exact Generated.varY i
  | det rows a b h =>
    rw [permuteRows_det]
    apply Based.det
    intro i
    simpa using h i

def permuteColsVar (e : Equiv.Perm (Fin n)) : VarsR n r → VarsR n r
  | .inl (s,j) => .inl (s,e j)
  | .inr (.inl j) => .inr (.inl (e j))
  | .inr (.inr j) => .inr (.inr (e j))

def permuteCols (e : Equiv.Perm (Fin n)) : PolyR n r →ₐ[ℂ] PolyR n r :=
  rename (permuteColsVar e)

@[simp] theorem permuteCols_X (e : Equiv.Perm (Fin n)) (s : VarsR n r) :
    permuteCols e (X s) = X (permuteColsVar e s) := rename_X _ _

theorem permuteCols_det (e : Equiv.Perm (Fin n)) (rows : Fin n → Fin r) (a b : Fin n → ℕ) :
    permuteCols e (detTerm rows a b) =
      (↑(e.sign : ℤ) : PolyR n r) * detTerm rows a b := by
  rw [detTerm, AlgHom.map_det, ← Matrix.det_permute']
  congr 1
  apply Matrix.ext
  intro i j
  simp [AlgHom.mapMatrix_apply, permuteColsVar]

theorem Based.permuteCols (e : Equiv.Perm (Fin n)) (h : Based S Q) :
    Based S (Chart.permuteCols e Q) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h k => rw [map_add]; exact h.add k
  | smul c hc _ h =>
    rw [map_mul]
    refine h.smul _ (hc.map_zero _ ?_ ?_)
    · intro i; rw [permuteCols_X]; exact Generated.varX (e i)
    · intro i; rw [permuteCols_X]; exact Generated.varY (e i)
  | det rows a b h =>
    rw [permuteCols_det]
    apply (Based.det rows a b h).smul
    simpa using Generated.const (n := n) (r := r) ((e.sign : ℤ) : ℂ)

@[simp] theorem permuteRows_symm (e : Equiv.Perm (Fin r)) (Q : PolyR n r) :
    permuteRows e.symm (permuteRows e Q) = Q := by
  have he : (permuteRows e.symm).comp (permuteRows e) = AlgHom.id ℂ (PolyR n r) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨s,j⟩ | k) <;> simp [permuteRowsVar]
  exact DFunLike.congr_fun he Q

@[simp] theorem permuteCols_symm (e : Equiv.Perm (Fin n)) (Q : PolyR n r) :
    permuteCols e.symm (permuteCols e Q) = Q := by
  have he : (permuteCols e.symm).comp (permuteCols e) = AlgHom.id ℂ (PolyR n r) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨s,j⟩ | (k | k)) <;> simp [permuteColsVar]
  exact DFunLike.congr_fun he Q

end IsoComm.Chart
