import Proof.StairPiece
import Proof.StairSecure

/-!
# Choosing the extra first-coordinate factor

The extra factor may be placed in a fixed column or in a particular
row of a layer. Subtracting the two choices kills one more alternative.
-/
noncomputable section
namespace IsoComm.Chart.Stair.Three
open MvPolynomial ModulePath

variable {m d : ℕ}
variable (x : Fin 3 → ℕ) (c : Fin m → Fin 3) (e : Fin d × Fin 3 ≃ Fin m)
    (k : Fin d → Fin 3 → ℕ) (V : Finset (Fin d))

def boost (l : Fin d) (i : Fin 3) (s : Fin d) (j : Fin 3) : ℕ :=
  k s j + if s = l then tick i j else 0

lemma level_boost (l : Fin d) (i : Fin 3) (σ : Assign 3 d) :
    level (boost k l i) σ = level k σ + tick (σ l i) := by
  funext j
  simp only [level,boost,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Pi.add_apply,tick,Equiv.symm_apply_eq]

def choice (σ : Assign 3 d) (j : Fin 3) : PolyR 3 m :=
  rename yVar (C (sign σ) * factor (guard x c e k V) (color e σ)) *
    mon (color e σ) (level k σ + tick j)

lemma generated_fixed :
    Generated d (∑ σ, choice x c e k V σ 1) := by
  simpa only [choice,height_read] using
    expansion e (readLayer e k) (guard x c e k V) (tick 1)

lemma generated_moving (l : Fin d) (i : Fin 3) :
    Generated d (∑ σ, choice x c e k V σ (σ l i)) := by
  simpa only [choice,height_read,level_boost,add_zero] using
    expansion e (readLayer e (boost k l i)) (guard x c e k V) 0

lemma choice_vanish {σ : Assign 3 d}
    (ha : ¬ allowed (guard x c e k V) (color e σ)) (j : Fin 3) :
    choice x c e k V σ j = 0 := by
  obtain ⟨t,ht⟩ := not_forall.mp ha
  simp [choice,factor_eq_zero (not_not.mp ht)]

variable {x c e k V} (h : Ratchet x c e k V)
include h

lemma Ratchet.identity_allowed : allowed (guard x c e k V) (color e 1) := by
  rw [color_one h.steps]
  intro t
  obtain ⟨⟨l,i⟩,rfl⟩ := e.surjective t
  rw [h.steps,mem_guard]
  simp [blockAt]

lemma Ratchet.zero_piece (σ : Assign 3 d) :
    Piece d (x,c) (choice x c e k V σ 0) 0 := by
  exact Piece.lower (z := (level k σ + tick 0,color e σ)) (degree_color e σ)
    (Or.inl (h.before_zero σ)) _

lemma Ratchet.one_piece (hx : x 0 = 0) (σ : Assign 3 d)
    (hs : allowed (guard x c e k V) (color e σ) → secure x c e V σ) :
    Piece d (x,c) (choice x c e k V σ 1)
      (if σ = 1 then factor (guard x c e k V) c else 0) := by
  by_cases he : σ = 1
  · subst σ
    have hc : Balanced d (x,c) := by
      intro i
      change degree c i = d
      rw [← color_one h.steps]
      exact degree_color e 1 i
    simp only [choice,sign_one,map_one,one_mul,color_one h.steps,h.level_id hx,ite_true]
    exact Piece.term hc _
  rw [ite_eq_right he]
  by_cases ha : allowed (guard x c e k V) (color e σ)
  · exact Piece.lower (z := (level k σ + tick 1,color e σ)) (degree_color e σ)
      (h.lower hx he ha (hs ha)) _
  rw [choice_vanish _ _ _ _ _ ha]
  exact Piece.zero _ _

lemma Ratchet.no_special (hx : x 0 = 0)
    (hn : ∀ l ∈ V, ¬ bad x c e l 0 2 ∧ ¬ bad x c e l 1 2) : Realize d (x,c) := by
  refine realize_family (x,c) (fun σ => choice x c e k V σ 1) _
    (guard_dvd _ _ _ _ _ h) (generated_fixed ..) ?_
  intro σ
  exact h.one_piece hx σ fun _ l hl => ⟨fun g => ((hn l hl).1 g).elim,
    fun g => ((hn l hl).2 g).elim⟩

end IsoComm.Chart.Stair.Three
