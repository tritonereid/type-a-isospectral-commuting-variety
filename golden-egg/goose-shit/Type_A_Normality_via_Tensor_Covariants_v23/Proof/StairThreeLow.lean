import Proof.StairThreeBase
import Proof.StairWindow

/-!
# Rotating the low column in rank three

At the last exceptional layer the low step occurs before the middle
step. Move the first low step to this layer. All preceding low steps
now sit one unit higher and the rest are unchanged.
-/
namespace IsoComm.Chart.Stair.Three

variable {m d : ℕ} {x : Fin 3 → ℕ} {c : Fin m → Fin 3}
  {e : Fin d × Fin 3 ≃ Fin m} {k : Fin d → Fin 3 → ℕ} {i j : Fin 3} {l : Fin d}

lemma Grid.steps_order (G : Grid x c e k) (i : Fin 3) (p : Equiv.Perm (Fin d)) :
    ∀ l j, c (order e i p (l,j)) = j := by
  intro l j
  by_cases h : j = i
  · subst j; rw [order_eq,G.steps]
  rw [order_ne _ _ _ h,G.steps]

lemma Grid.low_rotation (G : Grid x c e k) {r : Fin d}
    (hr : trouble x c e r) (hmax : ∀ l, r < l → ¬trouble x c e l)
    (ht : e (r,0) < e (r,2)) : ∃ f V, Ratchet x c f k V := by
  let u : Fin d := ⟨0,Nat.zero_lt_of_lt r.isLt⟩
  have hu (l : Fin d) : u ≤ l := Nat.zero_le _
  let p := rot u r (hu r)
  let f := order e 0 p
  have hf : ∀ l i, c (f (l,i)) = i := G.steps_order 0 p
  have h1 (l) : f (l,1) = e (l,1) := order_ne _ _ _ (by decide)
  have h2 (l) : f (l,2) = e (l,2) := order_ne _ _ _ (by decide)
  have h0 (l) : f (l,0) = e (p l,0) := order_eq _ _ _ _
  have hn (l) (hl : r < l) : f (l,0) = e (l,0) := by
    rw [h0,show p l = l from rot_outside (hu r) (.inr hl)]
  have hm (l) (hl : l < r) : Ht x c (f (l,0)).val 0 = ctr x l + 1 := by
    have hp : (p l).val = l.val + 1 := rot_inside (hu r) (hu l) hl
    have hj : ctr x (p l) = ctr x l + 1 := by simp [ctr,hp,Nat.add_assoc]
    have hs : ctr x (p l) < d := by
      have hh := ctr_lt (x:=x) hl
      exact hj.trans_lt (lt_of_le_of_lt hh hr.1)
    rw [h0,G.low _ hs,hj]
  have hc : Ht x c (e (r,2)).val 2 < Ht x c (e (r,2)).val 0 := by
    have hh : Ht x c ((e (r,0)).val+1) 0 ≤ Ht x c (e (r,2)).val 0 :=
      Ht_mono_time x c 0 (show (e (r,0)).val+1 ≤ (e (r,2)).val from ht)
    rw [Ht_succ,G.steps,ite_eq_left rfl,G.low _ hr.1] at hh
    rw [G.middle]
    exact hh
  have hv : bad x c f r 0 2 := by
    left
    have hq : ctr x u = x 2 := by simp [ctr,u]
    have hg : x 2 ≤ ctr x r := Nat.le_add_right ..
    have hs : Ht x c (f (r,0)).val 0 = x 2 := by
      rw [h0,show p r = u from rot_end u r (hu r),G.low u (hq.trans_lt (hg.trans_lt hr.1)),hq]
    constructor
    · rw [h2]
      apply height_time x c 0
      rw [hs]
      exact (hg.trans_eq (G.middle r).symm).trans_lt hc
    rw [Stair.ht,Stair.ht,encoded_lt,hs]
    have hl : x 2 ≤ Ht x c (f (r,0)).val 2 := Nat.le_add_right ..
    exact hl.lt_or_eq.imp_right fun h => ⟨h,by decide⟩
  refine ⟨f,{r},G.finish hf (by simp) ?_ ?_ ?_ ?_ (G.normal12 hf h1 h2)⟩
  · rintro l hl; obtain rfl := Finset.mem_singleton.mp hl
    exact ⟨hr.1,hr.2.1⟩
  · rintro l hl; obtain rfl := Finset.mem_singleton.mp hl
    exact .inl hv
  · apply count_forward hf
    intro l hl
    obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hl).2
    rcases (off_pivot ha).lt_or_gt with hl|hl
    · refine (forward (by decide : (0 : Fin 3) < 1) ?_ hb).2
      rw [hm _ hl,h1,G.high _ ((G.eq01 l).mp ha.1).2]
    exact G.normal01 (hmax _ hl) ha (hn _ hl) (h1 _) hb
  · have hx : x 0 ≤ x 2 := by rw [G.origin]; omega
    apply reverse_first (by decide : (0 : Fin 3) ≠ 2) hf hx r _ (e (r,2)).isLt.le hc
    intro l hl hne
    obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hl).2
    rcases hne.lt_or_gt with hl|hl
    · left
      refine ⟨?_,(backward (by decide : (0 : Fin 3) < 2) ?_ hb).2⟩
      · rw [h2]
        exact G.earlier hl
      rw [hm _ hl,h2,G.middle]
    right
    have ha' : Ht x c (f (l,0)).val 0 = ctr x l := by
      rw [hn _ hl,G.low _ ((G.eq02 l).mp ha.1)]
    have hh := forward (by decide : (0 : Fin 3) < 2)
      (show Ht x c (f (l,0)).val 0 = Ht x c (f (l,2)).val 2 by rw [ha',h2,G.middle]) hb
    refine ⟨?_,hh.2⟩
    have ht := height_time x c 2 (u:=e (r,2)) (v:=f (l,0))
      (by rw [G.middle,← hh.2,ha']; exact ctr_lt hl)
    exact ht.le

end IsoComm.Chart.Stair.Three
