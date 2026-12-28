import Proof.StairThreeBase
import Proof.StairWindow

/-!
# Rotating column one up to the last exceptional layer

If the middle step at the last exceptional layer comes first, rotate
column one. Inside the rotation the pairs now use equal levels. Later
comparisons of columns one and two are charged in the reverse direction.
The change of order at the cut pays for the exceptional first layer.
-/
namespace IsoComm.Chart.Stair.Three

variable {m d : ℕ} {x : Fin 3 → ℕ} {c : Fin m → Fin 3}
  {e : Fin d × Fin 3 ≃ Fin m} {k : Fin d → Fin 3 → ℕ} {r u l : Fin d}

private def rise (e : Fin d × Fin 3 ≃ Fin m) (hur : u ≤ r) :=
  order e 1 (rot u r hur).symm

private lemma rise_zero (hur : u ≤ r) (l : Fin d) :
    rise e hur (l,0) = e (l,0) := order_ne e _ _ (by decide)

private lemma rise_two (hur : u ≤ r) (l : Fin d) :
    rise e hur (l,2) = e (l,2) := order_ne e _ _ (by decide)

private lemma rise_outside (hur : u ≤ r) (hl : r < l) :
    rise e hur (l,1) = e (l,1) := by
  rw [rise,order_eq,rot_symm_outside hur (Or.inr hl)]

variable (G : Grid x c e k)
include G

private lemma high_steps (hur : u ≤ r) (l : Fin d) (i : Fin 3) :
    c (rise e hur (l,i)) = i := by
  by_cases hi : i = 1
  · rw [hi,rise,order_eq,G.steps]
  rw [rise,order_ne _ _ _ hi,G.steps]

private lemma high_middle (hur : u ≤ r) (hu : ctr x u + 1 = x 1)
    (hul : u < l) (hlr : l ≤ r) :
    Ht x c (rise e hur (l,1)).val 1 = ctr x l := by
  have hs := rot_symm_inside hur hul hlr
  rw [rise,order_eq,G.high]
  · unfold ctr; omega
  unfold ctr at *
  omega

private lemma high_bad (hur : u ≤ r) (hu : ctr x u + 1 = x 1)
    (hr : trouble x c e r) (ht : e (r,2) < e (r,0)) :
    bad x c (rise e hur) u 1 2 := by
  right
  unfold risk
  rw [rise_two,rise,order_eq,rot_symm_start]
  have h1 : e (r,0) < e (r,1) := by
    rcases lt_trichotomy (e (r,0)) (e (r,1)) with h|h|h
    · exact h
    · exact ((by decide : (0:Fin 3) ≠ 1) (congrArg Prod.snd (e.injective h))).elim
    have hp := Ht_mono_time x c 1
      (show (e (r,1)).val + 1 ≤ (e (r,0)).val from h)
    dsimp only at hp
    rw [Ht_succ,G.steps,ite_eq_left rfl,G.high r hr.2.1,hr.2.2] at hp
    omega
  have h2 : e (u,2) ≤ e (r,2) :=
    hur.lt_or_eq.elim (fun h => (G.earlier h).le) (fun h => by rw [h])
  refine ⟨h2.trans_lt (ht.trans h1),?_⟩
  rw [Stair.ht,Stair.ht,encoded_lt,G.middle]
  left
  exact (show ctr x u < x 1 by omega).trans_le (Nat.le_add_right _ _)


private lemma high_first (hur : u ≤ r) (hu : ctr x u + 1 = x 1)
    (hmax : ∀ l, r < l → ¬trouble x c e l) :
    Cap x c (rise e hur) k {u} 0 1 := by
  apply count_forward (high_steps G hur)
  intro l hl
  obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hl).2
  obtain ⟨h₀,h₁⟩ := (G.eq01 l).mp ha.1
  rcases le_or_gt l r with hlr|hrl
  · have hul : u < l := lt_of_le_of_ne (by unfold ctr at hu h₁; omega) (off_pivot ha).symm
    refine (forward (by decide : (0:Fin 3) < 1) ?_ hb).2
    rw [rise_zero,G.low l h₀,high_middle G hur hu hul hlr]
  exact G.normal01 (hmax l hrl) ha (rise_zero hur l) (rise_outside hur hrl) hb

private lemma high_second (hur : u ≤ r) (hu : ctr x u + 1 = x 1)
    (hr : trouble x c e r) (ht : e (r,2) < e (r,0)) :
    Cap x c (rise e hur) k {u} 1 2 := by
  have hc : Ht x c ((e (r,2)).val+1) 1 ≤ Ht x c ((e (r,2)).val+1) 2 := by
    have hh := height_le x c 1 ht.le
    rw [hr.2.2] at hh
    rw [Ht_succ,Ht_succ,G.steps,ite_eq_left rfl,ite_eq_right (by decide : (2:Fin 3) ≠ 1),
      Nat.add_zero,G.middle]
    exact hh
  apply forward_first (by decide : (1:Fin 3) ≠ 2) (high_steps G hur) G.deg G.descend
    u _ (e (r,2)).isLt hc
  intro l hl hlu
  obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hl).2
  have h₁ := (G.eq12 l).mp ha.1
  rcases le_or_gt l r with hlr|hrl
  · have hul : u < l := lt_of_le_of_ne (by unfold ctr at hu h₁; omega) hlu.symm
    have hh : Ht x c (rise e hur (l,1)).val 1 = Ht x c (rise e hur (l,2)).val 2 := by
      rw [rise_two,G.middle,high_middle G hur hu hul hlr]
    obtain ⟨hbefore,he⟩ := forward (by decide : (1:Fin 3) < 2) hh hb
    have h2 : e (l,2) ≤ e (r,2) :=
      hlr.lt_or_eq.elim (fun h => (G.earlier h).le) (fun h => by rw [h])
    rw [rise_two] at hbefore
    exact .inl ⟨Nat.lt_succ_of_le (hbefore.le.trans h2),he⟩
  have hh : Ht x c (rise e hur (l,1)).val 1 = Ht x c (rise e hur (l,2)).val 2 + 1 := by
    rw [rise_two,G.middle,rise_outside hur hrl,G.high l h₁]
  refine .inr ⟨?_,(backward (by decide : (1:Fin 3) < 2) hh hb).2⟩
  rw [rise_two]
  exact G.earlier hrl


lemma Grid.high_rotation (hr : trouble x c e r) (hmax : ∀ l, r < l → ¬trouble x c e l)
    (ht : e (r,2) < e (r,0)) : ∃ f V, Ratchet x c f k V := by
  have hs := G.descend
  have hb := hr.2.1
  unfold ctr at hb
  let u : Fin d := ⟨x 1 - x 2 - 1,by omega⟩
  have hur : u ≤ r := by change x 1 - x 2 - 1 ≤ r.val; omega
  have hu : ctr x u + 1 = x 1 := by unfold ctr u; simp; omega
  refine ⟨rise e hur,{u},G.finish (high_steps G hur) (by simp) ?_ ?_
    (high_first G hur hu hmax)
    (G.normal02 (high_steps G hur) (rise_zero hur) (rise_two hur))
    (high_second G hur hu hr ht)⟩
  · intro l hl
    obtain rfl := Finset.mem_singleton.mp hl
    exact ⟨lt_of_le_of_lt (Nat.add_le_add_left hur (x 2)) hr.1,hu.ge⟩
  · intro l hl
    obtain rfl := Finset.mem_singleton.mp hl
    exact .inr (high_bad G hur hu hr ht)

end IsoComm.Chart.Stair.Three
