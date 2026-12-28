import Proof.StairThree
import Proof.StairQuotient

/-!
# The unrotated layers in rank three

With starting profile (0,b,a), first remove one unit from b. Group the
steps of the resulting path by heights modulo d, then resort the layers
in chronological order of the middle column, whose label is 2.
-/

namespace IsoComm.Chart.Stair.Three

variable {m d : ℕ} {x : Fin 3 → ℕ} {c : Fin m → Fin 3}
  {e : Fin d × Fin 3 ≃ Fin m} {k : Fin d → Fin 3 → ℕ}

def ctr (x : Fin 3 → ℕ) (l : Fin d) : ℕ := x 2 + l.val

structure Grid (x : Fin 3 → ℕ) (c : Fin m → Fin 3) (e : Fin d × Fin 3 ≃ Fin m)
    (k : Fin d → Fin 3 → ℕ) : Prop where
  origin : x 0 = 0
  descend : x 2 < x 1
  deg : ∀ i, degree c i = d
  steps : ∀ l i, c (e (l,i)) = i
  zero : ∀ l, k l 0 = 0
  le : ∀ l, k l 2 ≤ k l 1
  sum_one : (∑ l, k l 1) + 1 = x 1
  sum_two : (∑ l, k l 2) = x 2
  middle : ∀ l, Ht x c (e (l,2)).val 2 = ctr x l
  low : ∀ l, ctr x l < d → Ht x c (e (l,0)).val 0 = ctr x l
  high : ∀ l, x 1 ≤ ctr x l + 1 → Ht x c (e (l,1)).val 1 = ctr x l + 1
  eq02 : ∀ l, k l 0 = k l 2 ↔ ctr x l < d
  eq12 : ∀ l, k l 1 = k l 2 ↔ x 1 ≤ ctr x l + 1

theorem exists_grid (hd : 0 < d) (hx : x 0 = 0) (hb : x 2 < x 1)
    (hc : ∀ i, degree c i = d) :
    ∃ (e : Fin d × Fin 3 ≃ Fin m) (k : Fin d → Fin 3 → ℕ), Grid x c e k := by
  let y : Fin 3 → ℕ := fun i => if i = 1 then x i - 1 else x i
  have hy0 : y 0 = 0 := hx
  have hy1 : y 1 + 1 = x 1 := by change x 1 - 1 + 1 = x 1; omega
  have hy2 : y 2 = x 2 := rfl
  have hle : y 2 ≤ y 1 := by omega
  obtain ⟨f,hf⟩ := layers y c hc
  have hf' (l i) := (hf l i).1
  obtain ⟨p,hp⟩ := prior_bijective hc hf' 2
  let e := (Equiv.prodCongr p.symm (Equiv.refl (Fin 3))).trans f
  let k (l : Fin d) (i : Fin 3) := weight d y c (f (p.symm l,i))
  have he (l i) : c (e (l,i)) = i := hf' _ _
  have hm (l : Fin d) : Ht y c (e (l,2)).val 2 = ctr x l := by
    have hu := hp (p.symm l)
    rw [Equiv.apply_symm_apply] at hu
    exact congrArg (x 2 + ·) hu.symm
  have hs (i : Fin 3) : (∑ l, k l i) = y i := by
    rw [show k = fun l i => weight d y c (f (p.symm l,i)) from rfl,
      Equiv.sum_comp p.symm (fun l => weight d y c (f (l,i)))]
    exact congrFun (weight_total y hd hc hf') _
  have hz (l : Fin d) : k l 0 = 0 := by
    have hu := Ht_step_bounds y c hc (f (p.symm l,0))
    rw [hf',hy0,zero_add] at hu
    change weight d y c (f (p.symm l,0)) = 0
    rw [weight,hf',Nat.div_eq_of_lt hu.2]
  have hq (l : Fin d) (i : Fin 3) : k l i = k l 2 ↔
      Ht y c (e (l,i)).val i = ctr x l := by
    have hi := level_identity hf (p.symm l) i
    have hj := level_identity hf (p.symm l) 2
    change d * k l i + (p.symm l).val = Ht y c (e (l,i)).val i at hi
    change d * k l 2 + (p.symm l).val = Ht y c (e (l,2)).val 2 at hj
    rw [hm] at hj
    rw [← hi,← hj,Nat.add_right_cancel_iff,Nat.mul_right_inj hd.ne']
  have h02 (l : Fin d) : k l 0 = k l 2 ↔ ctr x l < d := by
    show k l 0 = weight d y c (f (p.symm l,2)) ↔ _
    rw [hz,weight,hf',show Ht y c (f (p.symm l,2)).val 2 = ctr x l from hm l,
      eq_comm,Nat.div_eq_zero_iff_lt hd]
  have h12 (l : Fin d) : k l 1 = k l 2 ↔ x 1 ≤ ctr x l + 1 := by
    have hu := Ht_step_bounds y c hc (e (l,1))
    rw [he] at hu
    constructor
    · intro hh
      rw [(hq l 1).mp hh] at hu
      omega
    intro hh
    by_contra hn
    have hh' : k l 2 < k l 1 :=
      lt_of_le_of_ne (weight_mono hc hf _ hle) (Ne.symm hn)
    have hmul := Nat.mul_le_mul_left d (show k l 2 + 1 ≤ k l 1 from hh')
    rw [Nat.mul_add,Nat.mul_one] at hmul
    have hi := level_identity hf (p.symm l) 1
    have hj := level_identity hf (p.symm l) 2
    change d * k l 1 + (p.symm l).val = Ht y c (e (l,1)).val 1 at hi
    change d * k l 2 + (p.symm l).val = Ht y c (e (l,2)).val 2 at hj
    rw [hm] at hj
    omega
  refine ⟨e,k,hx,hb,hc,he,hz,fun _ => weight_mono hc hf _ hle,
    by rw [hs,hy1],by rw [hs,hy2],hm,?_,?_,h02,h12⟩
  · intro l hl
    exact (hq l 0).mp ((h02 l).mpr hl)
  · intro l hl
    have hh := (hq l 1).mp ((h12 l).mpr hl)
    unfold Ht at hh ⊢
    omega

lemma Grid.eq01 (G : Grid x c e k) (l : Fin d) :
    k l 0 = k l 1 ↔ ctr x l < d ∧ x 1 ≤ ctr x l + 1 := by
  rw [← G.eq02,← G.eq12]
  have := G.le l
  have := G.zero l
  omega

end IsoComm.Chart.Stair.Three
