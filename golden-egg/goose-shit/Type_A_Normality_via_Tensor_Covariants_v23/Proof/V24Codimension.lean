import Proof.Hartogs
import Proof.V19DepthY
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Flat.Basic

/-! # Height at least two at a triple coincidence -/

noncomputable section
namespace IsoComm.V23.Triples
open V19 MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ}

lemma independent {P : Ideal (Y n)} [P.IsPrime] {i j k : Fin n}
    (hi : i ≠ j) (hk : i ≠ k) (hj : j ≠ k) (h : X i - X j ∈ P) (e : X i - X k ∈ P) :
    2 ≤ P.height := by
  let g : Fin n → Y n := fun l => if l = i then X j else X l
  let Q := RingHom.ker (aeval (R:=ℂ) g).toRingHom
  have : Q.IsPrime := RingHom.ker_isPrime _
  have h₁ : ⊥ < Q := by
    apply bot_lt_iff_ne_bot.mpr
    intro he
    have hx : X i - X j ∈ Q := by
      change aeval (R:=ℂ) g (X i - X j) = 0
      simp [g,hi.symm]
    rw [he,Ideal.mem_bot] at hx
    exact hi (X_injective (sub_eq_zero.mp hx))
  have h₂ : Q < P := by
    refine lt_of_le_not_ge ?_ (fun he => ?_)
    · intro x hx
      change aeval (R:=ℂ) g x = 0 at hx
      have hd : ∀ l : Fin n, (X i - X j : Y n) ∣ X l - g l := by
        intro l
        by_cases hl : l = i <;> simp [g,hl]
      have he : (X i - X j : Y n) ∣ x := by
        simpa only [aeval_X_left_apply,hx,sub_zero] using dvd_aeval_sub_of_forall_dvd_sub x hd
      exact P.mem_of_dvd he h
    · have hx : aeval (R:=ℂ) g (X i - X k) = 0 := he e
      simp [g,hk.symm] at hx
      exact hj (X_injective (sub_eq_zero.mp hx))
  have h₃ := Ideal.height_add_one_le_of_lt_of_isPrime h₁
  have h₄ := Ideal.height_add_one_le_of_lt_of_isPrime h₂
  exact le_trans (show 2 ≤ (⊥ : Ideal (Y n)).height + 1 + 1 by
      exact (show (2 : ℕ∞) = 0+1+1 by norm_num).le.trans
        (add_le_add_left (add_le_add_left zero_le _) _))
    ((add_le_add_left h₃ 1).trans h₄)

theorem codimension {A : Type} [CommRing A] [IsNoetherianRing A]
    [Algebra (Y n) A] [Module.Flat (Y n) A] (a : Fin n → A)
    (P : Ideal A) [P.IsPrime]
    (h : ¬ noTriple a (fun i => algebraMap (Y n) A (X i)) P) :
    2 ≤ P.height := by
  unfold noTriple at h
  push Not at h
  obtain ⟨i,j,k,hij,hik,hjk,-,-,hu,hv⟩ := h
  have le : 2 ≤ (P.under (Y n)).height :=
    independent hij hik hjk (by
      change algebraMap (Y n) A (X i - X j) ∈ P
      rw [map_sub]
      exact hu) (by
      change algebraMap (Y n) A (X i - X k) ∈ P
      rw [map_sub]
      exact hv)
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (P.under (Y n)) P]
  exact le.trans le_self_add

end IsoComm.V23.Triples
