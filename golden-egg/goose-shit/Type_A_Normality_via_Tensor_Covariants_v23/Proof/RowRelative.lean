import Proof.RowGlobal
import Proof.PinSlot

/-!
# Pair conditions away from a prescribed set of labels

Deleting a single variable at an exceptional label, taking differences,
and dividing by a spectral variable preserve the pair conditions away from
the exceptional set. For at most one exceptional label these conditions
suffice to lift after multiplication by the separator.
-/

noncomputable section
namespace IsoComm.Chart.Row

open MvPolynomial

variable {n r : ℕ} {P Q : PolyR n r} {S : Finset (Fin n)}

def labelOf : VarsR n r → Fin n
  | .inl (_,j) => j
  | .inr (.inl j) => j
  | .inr (.inr j) => j

lemma collapse_label (i j : Fin n) (z : VarsR n r) :
    labelOf (Word.collapse i j z) = CRT.merge (i,j) (labelOf z) := by
  rcases z with ⟨a,b⟩|b|b <;> rfl

lemma collapse_fixed (i j : Fin n) (z : VarsR n r) (h : labelOf z ≠ j) :
    Word.collapse i j z = z := by
  rcases z with ⟨a,b⟩|b|b <;> simp [Word.collapse,gVar,xVar,yVar,CRT.merge,
    show b ≠ j from h]

lemma collapse_preimage {i j : Fin n} (s : VarsR n r) (hi : labelOf s ≠ i)
    (hj : labelOf s ≠ j) (z : VarsR n r) : Word.collapse i j z = s ↔ z = s := by
  by_cases hz : labelOf z = j
  · constructor
    · intro h
      have := congrArg labelOf h
      rw [collapse_label,CRT.merge,ite_eq_left hz] at this
      exact False.elim (hi this.symm)
    · rintro rfl; contradiction
  · rw [collapse_fixed _ _ _ hz]

lemma collapse_clear {i j : Fin n} (s : VarsR n r) (hi : labelOf s ≠ i)
    (hj : labelOf s ≠ j) (P : PolyR n r) :
    rename (Word.collapse i j) (clearVar s P) =
      clearVar s (rename (Word.collapse i j) P) := by
  have he : (rename (Word.collapse i j)).comp (clearVar s) =
      (clearVar s).comp (rename (Word.collapse i j)) := by
    apply MvPolynomial.algHom_ext
    intro z
    simp only [AlgHom.comp_apply,AlgHom.comp_apply,rename_X,clear_X,clear_X,collapse_preimage s hi hj]
    split <;> simp
  exact DFunLike.congr_fun he P

structure Relative (S : Finset (Fin n)) (P : PolyR n r) : Prop where
  weight : IsWeightedHomogeneous (columnWeight n r) P (fun _ => 1)
  pair : ∀ i j, i ≠ j → i ∉ S → j ∉ S → rename (Word.collapse i j) P = 0

namespace Relative

lemma of_generated (S : Finset (Fin n)) (h : Generated 1 P) : Relative S P :=
  ⟨h.weight,fun i j hij _ _ => (Word.pair_iff_collapse h.weight).mp h.pair i j hij⟩

lemma sub (h : Relative S P) (g : Relative S Q) : Relative S (P-Q) where
  weight := h.weight.sub g.weight
  pair i j hij hi hj := by rw [map_sub,h.pair i j hij hi hj,g.pair i j hij hi hj,sub_zero]

lemma clear (h : Relative S P) (s : VarsR n r) (hs : labelOf s ∈ S) :
    Relative S (clearVar s P) where
  weight := by
    apply weight_of_colRescale
    intro j
    let F := aeval (R := ℂ) (colRescale (r := r) j 2)
    have he : F.comp (clearVar s) = (clearVar s).comp F := by
      apply MvPolynomial.algHom_ext
      intro z
      rw [AlgHom.comp_apply,AlgHom.comp_apply,clear_X]
      unfold F
      rw [aeval_X,colRescale,map_mul,show clearVar s (C _) = _ from (clearVar s).commutes _,
        clear_X]
      split <;> simp [colRescale,algebraMap_eq]
    change (F.comp (clearVar s)) P = _
    rw [he, AlgHom.comp_apply, show F P = _ from colRescale_of_weight h.weight j 2,map_mul,
      show clearVar s (C _) = _ from (clearVar s).commutes _]
    rfl
  pair i j hij hi hj := by
    rw [collapse_clear (i := i) (j := j) s (fun e => hi (e ▸ hs)) (fun e => hj (e ▸ hs)),
      h.pair i j hij hi hj,map_zero]

lemma divide (t : Fin n ⊕ Fin n) (h : Relative S (X (.inr t) * P)) : Relative S P where
  weight := by
    apply weight_of_colRescale
    intro j
    have he := colRescale_of_weight h.weight j 2
    rw [map_mul,aeval_X,colRescale,show columnWeight n r (.inr t) j = 0 from rfl,
      pow_zero,map_one,one_mul,mul_left_comm (C _)] at he
    exact mul_left_cancel₀ (X_ne_zero _) he
  pair i j hij hi hj := by
    have he := h.pair i j hij hi hj
    rw [map_mul,rename_X] at he
    exact (mul_eq_zero.mp he).resolve_left (X_ne_zero _)

lemma clear_denom (hI : Interpolation n r 1) {H : Contraction n} (h : H.Separates S)
    (hS : S.card ≤ 1) (hp : Relative S P) : Generated 1 (H.D • P) := by
  have hw : IsWeightedHomogeneous (columnWeight n r) (H.D • P) (fun _ => 1) := by
    rw [smul_eq]
    have h0 : IsWeightedHomogeneous (columnWeight n r) (includeCoeff r H.D) 0 :=
      (coeff_generated H.D).weight
    simpa only [zero_add] using h0.mul hp.weight
  apply hI _ hw
  rw [Word.pair_iff_collapse hw]
  intro i j hij
  rw [smul_eq,map_mul]
  by_cases hi : i ∈ S
  · have hj : j ∉ S := fun hj => hij (Finset.card_le_one.mp hS i hi j hj)
    rw [h.collapse hij (Or.inl ⟨hi,hj⟩),zero_mul]
  by_cases hj : j ∈ S
  · rw [h.collapse hij (Or.inr ⟨hj,hi⟩),zero_mul]
  rw [hp.pair i j hij hi hj,mul_zero]

end Relative
end IsoComm.Chart.Row
