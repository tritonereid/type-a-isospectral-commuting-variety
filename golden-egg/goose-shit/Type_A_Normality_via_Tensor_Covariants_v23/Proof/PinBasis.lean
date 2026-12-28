import Proof.PinForm

/-!
# Recovering an alternating form by omitting one slot

Modulo constant rows, vectors of length n+2 have a basis of length n+1.
An alternating form in n rows is determined by the n+1 values obtained
by omitting one element of that basis.
-/

noncomputable section
namespace IsoComm.Chart.Pinned

variable {n r : ℕ}

def skip (j : Fin (n+1)) : Vec n →ₗ[ℂ] Vec (n+1) where
  toFun v := j.insertNth 0 v
  map_add' u v := by
    funext i
    by_cases hi : i = j
    · subst i; simp
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
    simp
  map_smul' a v := by
    funext i
    by_cases hi : i = j
    · subst i; simp
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
    simp

@[simp] theorem skip_eq (j : Fin (n+1)) (v : Vec n) : skip j v j = 0 := by
  simp [skip]

@[simp] theorem skip_other (j : Fin (n+1)) (v : Vec n) (i : Fin n) :
    skip j v (j.succAbove i) = v i := by
  simp [skip]

theorem skip_exists (j : Fin (n+1)) (v : Vec (n+1)) (h : v j = 0) :
    ∃ u, skip j u = v := by
  refine ⟨fun i => v (j.succAbove i),?_⟩
  funext i
  by_cases hi : i = j
  · subst i; simp [h]
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
  rw [skip_other]

theorem top_test (A : Alt (n+1) n)
    (h : ∀ j, A (fun i => skip j (Pi.basisFun ℂ (Fin n) i)) = 0) : A = 0 := by
  have hh (j) : A.compLinearMap (skip j) = 0 :=
    (AlternatingMap.map_basis_eq_zero_iff (Pi.basisFun ℂ (Fin n)) _).mp (h j)
  apply AlternatingMap.coe_multilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ (Fin (n+1)))
  intro f
  have hs : ¬ Function.Surjective f := by
    intro hf
    have := Fintype.card_le_of_surjective f hf
    simp at this
  obtain ⟨j,hj⟩ := not_forall.mp hs
  have ha (i) : ∃ u, skip j u = Pi.basisFun ℂ (Fin (n+1)) (f i) := by
    apply skip_exists
    have he : f i ≠ j := fun h => hj ⟨i,h⟩
    simp [he.symm]
  choose u hu using ha
  change A (fun i => Pi.basisFun ℂ _ (f i)) = 0
  simp_rw [← hu]
  exact DFunLike.congr_fun (hh j) u

theorem mod_const_test (A : Alt (n+1) r)
    (hc : ∀ (u : Rows (n+1) r) (i : Fin r), u i = 1 → A u = 0)
    (h : A.compLinearMap (skip 0) = 0) : A = 0 := by
  have haux (s : Finset (Fin r)) (u : Rows (n+1) r)
      (hu : ∀ i ∉ s, u i 0 = 0) : A u = 0 := by
    induction s using Finset.induction_on generalizing u with
    | empty =>
      choose v hv using fun i => skip_exists 0 (u i) (hu i (by simp))
      rw [show u = _ from (funext hv).symm]
      exact DFunLike.congr_fun h v
    | @insert i s hi ih =>
      let v := u i - u i 0 • (1 : Vec (n+1))
      have hz := ih (Function.update u i v) (by
        intro j hj
        by_cases he : j = i
        · subst j; simp [v]
        rw [Function.update_of_ne he]; exact hu j (by simp [hj,he]))
      have hv : v + u i 0 • (1 : Vec (n+1)) = u i := sub_add_cancel ..
      calc
        A u = A (Function.update u i (v + u i 0 • (1 : Vec (n+1)))) := by simp [hv]
        _ = 0 := by rw [A.map_update_add,A.map_update_smul,hz,hc _ i (by simp),smul_zero,zero_add]
  exact AlternatingMap.ext fun u => haux Finset.univ u (by simp)

def tests (i : Fin (n+2)) (k : Fin (n+1)) : Rows (n+2) n :=
  fun a => skip i (skip k (Pi.basisFun ℂ (Fin n) a))

theorem tests_apply (i : Fin (n+2)) (k : Fin (n+1)) (a : Fin n) (j : Fin (n+2)) :
    tests i k a j = if j = i.succAbove (k.succAbove a) then 1 else 0 := by
  by_cases hi : j = i
  · subst j; simp [tests,(i.succAbove_ne _).symm]
  obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hi
  by_cases hk : t = k
  · subst t; simp [tests,Fin.succAbove_right_injective.eq_iff,(k.succAbove_ne _).symm]
  obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq hk
  simp [tests,Fin.succAbove_right_injective.eq_iff,Pi.single_apply]

theorem all_test (A : Alt (n+2) n)
    (hc : ∀ (u : Rows (n+2) n) (i : Fin n), u i = 1 → A u = 0)
    (h : ∀ k, A (tests 0 k) = 0) : A = 0 :=
  mod_const_test A hc (top_test _ h)

end IsoComm.Chart.Pinned
