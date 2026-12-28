import Proof.PinBasis

/-!
# A determinant representing the normalized alternating form

Two selected slots are omitted from the basis rows. The determinant is
zero precisely when the new row takes equal values at those two slots.
-/

noncomputable section
namespace IsoComm.Chart.Pinned
open Matrix MvPolynomial FischerRows

variable {n : ℕ}

def expanded (t : Vec (n+2)) (u : Rows (n+2) n) : Matrix (Fin (n+2)) (Fin (n+2)) ℂ :=
  Matrix.of (Fin.cons t (Fin.cons (fun _ => 1) u))

@[simp] theorem first (t : Vec (n+2)) (u : Rows (n+2) n) (j : Fin (n+2)) :
    expanded t u 0 j = t j := by simp [expanded]

@[simp] theorem second (t : Vec (n+2)) (u : Rows (n+2) n) (j : Fin (n+2)) :
    expanded t u (Fin.succ 0) j = 1 := by simp [expanded]

@[simp] theorem secondOne (t : Vec (n+2)) (u : Rows (n+2) n) (j : Fin (n+2)) :
    expanded t u 1 j = 1 := second t u j

@[simp] theorem later (t : Vec (n+2)) (u : Rows (n+2) n) (a : Fin n) (j : Fin (n+2)) :
    expanded t u a.succ.succ j = u a j := by simp [expanded]

lemma change_first (t : Vec (n+2)) (u : Rows (n+2) n) (x : Vec (n+2)) :
    (expanded t u).updateRow 0 x = expanded x u := by
  ext a j
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => ?_) a) a
  · simp [updateRow_apply]
  · simp [updateRow_apply]
  · simp [updateRow_apply]

lemma change_later [DecidableEq (Fin n)] (t : Vec (n+2)) (u : Rows (n+2) n)
    (i : Fin n) (v : Vec (n+2)) :
    expanded t (Function.update u i v) = (expanded t u).updateRow i.succ.succ v := by
  ext a j
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => ?_) a) a
  · simp [updateRow_apply,(Fin.succ_ne_zero i.succ).symm]
  · simp [updateRow_apply,show (1 : Fin (n+2)) ≠ i.succ.succ from (Fin.succ_injective _).ne (Fin.succ_ne_zero i).symm]
  · by_cases h : b = i
    · subst b; simp [updateRow_apply]
    · simp [updateRow_apply,h]

def determinant (t : Vec (n+2)) : Alt (n+2) n where
  toFun u := (expanded t u).det
  map_update_add' u i x y := by
    simp only [change_later]; exact det_updateRow_add ..
  map_update_smul' u i b v := by
    simp only [change_later]; exact det_updateRow_smul ..
  map_eq_zero_of_eq' u i j hu hij := by
    apply Matrix.det_zero_of_row_eq (i := i.succ.succ) (j := j.succ.succ) (by simpa)
    funext k
    rw [later,later,hu]

theorem determinant_const (t : Vec (n+2)) (u : Rows (n+2) n) (i : Fin n)
    (he : u i = 1) : determinant t u = 0 := by
  change (expanded t u).det = 0
  apply Matrix.det_zero_of_row_eq (i := i.succ.succ) (j := Fin.succ 0) ((Fin.succ_injective _).ne (Fin.succ_ne_zero i))
  funext k
  rw [later,second,he]; rfl

theorem tests_left (i : Fin (n+2)) (k : Fin (n+1)) (a : Fin n) :
    tests i k a i = 0 := by simp [tests]

theorem tests_right (i : Fin (n+2)) (k : Fin (n+1)) (a : Fin n) :
    tests i k a (i.succAbove k) = 0 := by simp [tests]

theorem determinant_tests (t : Vec (n+2)) (i : Fin (n+2)) (k : Fin (n+1)) :
    determinant t (tests i k) = 0 ↔ t i = t (i.succAbove k) := by
  change (expanded t (tests i k)).det = 0 ↔ _
  constructor
  · intro h
    by_contra hn
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have hz (a : Fin n) : v (i.succAbove (k.succAbove a)) = 0 := by
      have h' := congrFun he a.succ.succ
      simpa [Matrix.mulVec,dotProduct,tests_apply,ite_mul] using h'
    have h₀ : t i * v i + t (i.succAbove k) * v (i.succAbove k) = 0 := by
      have h' := congrFun he 0
      rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succAbove _ i,
        Fin.sum_univ_succAbove _ k] at h'
      simpa [hz] using h'
    have h₁ : v i + v (i.succAbove k) = 0 := by
      have h' := congrFun he (Fin.succ 0)
      rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succAbove _ i,
        Fin.sum_univ_succAbove _ k] at h'
      simpa [hz] using h'
    have h₂ : v i = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hn)
      linear_combination h₀ - t (i.succAbove k) * h₁
    apply hv
    funext j
    by_cases hj : j = i
    · subst j; exact h₂
    obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq hj
    by_cases hb : b = k
    · subst b; rw [h₂,zero_add] at h₁; exact h₁
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hb
    exact hz a
  · intro h
    apply Matrix.det_zero_of_column_eq (i.succAbove_ne k).symm
    intro a
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => ?_) a) a
    · simpa
    · simp
    · simp [tests_left,tests_right]

theorem determinant_add (t s : Vec (n+2)) (u : Rows (n+2) n) :
    determinant (t+s) u = determinant t u + determinant s u := by
  have h := Matrix.det_updateRow_add (expanded t u) 0 t s
  simp only [change_first] at h
  exact h

theorem determinant_scale (a : ℂ) (t : Vec (n+2)) (u : Rows (n+2) n) :
    determinant (a • t) u = a * determinant t u := by
  have h := Matrix.det_updateRow_smul (expanded t u) 0 a t
  rw [change_first,change_first] at h
  exact h

def norm (k : Fin (n+1)) : ℂ := determinant (Pi.single k.succ 1) (tests 0 k)

theorem norm_ne (k : Fin (n+1)) : norm k ≠ 0 := by
  simp [norm,determinant_tests]

def coordinates (A : Alt (n+2) n) : Vec (n+2) :=
  Fin.cons 0 fun k => A (tests 0 k) / norm k

theorem coordinates_spec (A : Alt (n+2) n)
    (hc : ∀ (u : Rows (n+2) n) (i : Fin n), u i = 1 → A u = 0) :
    A = determinant (coordinates A) := by
  apply sub_eq_zero.mp
  apply all_test
  · intro u i hu
    rw [sub_apply,hc u i hu,determinant_const _ _ _ hu,sub_zero]
  intro k
  let w : Vec (n+2) := Pi.single k.succ 1
  let b := A (tests 0 k) / norm k
  have he := (determinant_tests (coordinates A - b • w) 0 k).mpr
    (by simp [coordinates,w,b])
  have hd := determinant_add (coordinates A - b • w) (b • w) (tests 0 k)
  rw [sub_add_cancel,he,zero_add,determinant_scale] at hd
  change _ = b * norm k at hd
  rw [sub_apply,hd,div_mul_cancel₀ _ (norm_ne k),sub_self]

end IsoComm.Chart.Pinned
