import Proof.StairThree

/-!
# Cycling a consecutive interval of layers

One column of an assignment may be shifted by a cycle or its inverse
while all other columns stay fixed.
-/

namespace IsoComm.Chart.Stair.Three

variable {d m : ℕ}

private def forward (u v : Fin d) (l : Fin d) : Fin d :=
  if hl : u ≤ l ∧ l < v then ⟨l.val+1,by omega⟩ else if l = v then u else l

private def backward (u v : Fin d) (l : Fin d) : Fin d :=
  if hl : u < l ∧ l ≤ v then ⟨l.val-1,by omega⟩ else if l = u then v else l

def rot (u v : Fin d) (h : u ≤ v) : Equiv.Perm (Fin d) where
  toFun := forward u v
  invFun := backward u v
  left_inv := by
    intro l
    apply Fin.ext
    unfold forward backward
    split_ifs <;> simp only [Fin.ext_iff,Fin.lt_def,Fin.le_def] at * <;> try omega
    contradiction
  right_inv := by
    intro l
    apply Fin.ext
    unfold forward backward
    split_ifs <;> simp only [Fin.ext_iff,Fin.lt_def,Fin.le_def] at * <;> try omega
    contradiction

lemma rot_inside {u v l : Fin d} (h : u ≤ v) (hl : u ≤ l) (hr : l < v) :
    (rot u v h l).val = l.val+1 := by simp [rot,forward,hl,hr]

lemma rot_end (u v : Fin d) (h : u ≤ v) : rot u v h v = u := by simp [rot,forward]

lemma rot_outside {u v l : Fin d} (h : u ≤ v) (hl : l < u ∨ v < l) :
    rot u v h l = l := by
  change forward u v l = l
  unfold forward
  split_ifs <;> omega

lemma rot_symm_inside {u v l : Fin d} (h : u ≤ v) (hl : u < l) (hr : l ≤ v) :
    ((rot u v h).symm l).val + 1 = l.val := by
  change (backward u v l).val + 1 = l.val
  simp [backward,hl,hr]
  omega

lemma rot_symm_start (u v : Fin d) (h : u ≤ v) : (rot u v h).symm u = v :=
  (rot u v h).symm_apply_eq.mpr (rot_end u v h).symm

lemma rot_symm_outside {u v l : Fin d} (h : u ≤ v) (hl : l < u ∨ v < l) :
    (rot u v h).symm l = l :=
  (rot u v h).symm_apply_eq.mpr (rot_outside h hl).symm

def order (e : Fin d × Fin 3 ≃ Fin m) (i : Fin 3) (p : Equiv.Perm (Fin d)) :
    Fin d × Fin 3 ≃ Fin m :=
  Equiv.trans
    { toFun := fun z => (if z.2 = i then p z.1 else z.1,z.2)
      invFun := fun z => (if z.2 = i then p.symm z.1 else z.1,z.2)
      left_inv := by rintro ⟨l,j⟩; by_cases h : j = i <;> simp [h]
      right_inv := by rintro ⟨l,j⟩; by_cases h : j = i <;> simp [h] } e

@[simp] lemma order_eq (e : Fin d × Fin 3 ≃ Fin m) (i : Fin 3) (p : Equiv.Perm (Fin d))
    (l : Fin d) : order e i p (l,i) = e (p l,i) := by simp [order]

lemma order_ne (e : Fin d × Fin 3 ≃ Fin m) {i j : Fin 3} (p : Equiv.Perm (Fin d))
    (l : Fin d) (h : j ≠ i) : order e i p (l,j) = e (l,j) := by simp [order,h]

end IsoComm.Chart.Stair.Three
