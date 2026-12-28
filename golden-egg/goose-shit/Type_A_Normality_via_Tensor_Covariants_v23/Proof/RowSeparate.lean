import Proof.RowProjection
import Proof.WordRegular

/-!
# A polynomial projector separating the origin labels

The same linear coordinate separates every origin label from every other
label at the prime. The selected numerator is forced to vanish at the
origin labels, so the contraction acts there by a common scalar.
-/

noncomputable section
namespace IsoComm.Chart.Row

open MvPolynomial

variable {n r : ℕ} {S : Finset (Fin n)}

def avoid (t : Coeff n) (S : Finset (Fin n)) (j : Fin n) :=
  ∏ i ∈ S, (line t j - line t i)

lemma avoid_zero (t : Coeff n) {j : Fin n} (hj : j ∈ S) : avoid t S j = 0 :=
  Finset.prod_eq_zero (f := fun i => line t j - line t i) hj (sub_self _)

lemma mult_avoid (t : Coeff n) (S : Finset (Fin n)) : Multiplier (avoid t S) := by
  induction S using Finset.induction_on with
  | empty => simpa only [avoid,Finset.prod_empty] using! Multiplier.const (1 : Coeff n)
  | @insert i S hi ih =>
    have he : avoid t (insert i S) = fun j => (line t j - line t i) * avoid t S j := by
      funext j; rw [avoid,Finset.prod_insert hi];rfl
    rw [he]
    exact ((mult_line t).sub (Multiplier.const _)).mul ih

namespace Contraction

structure Separates (H : Contraction n) (S : Finset (Fin n)) : Prop extends H.Selects S where
  cross : ∀ i ∈ S, ∀ j, j ∉ S → line H.c j - line H.c i ∣ H.D

theorem exists_separator (p : Ideal (Coeff n)) [hp : p.IsPrime] :
    ∃ H : Contraction n, H.D ∉ p ∧ H.Separates (origins p) := by
  obtain ⟨t,ht⟩ := exists_line p
  let S := origins p
  let L (j : Fin n) := line t j * avoid t S j
  have hl : Multiplier L := (mult_line t).mul (mult_avoid t S)
  obtain ⟨U,hu,he⟩ := hl.cofactor Sᶜ
  let D := ∏ j ∈ Sᶜ, L j
  let H : Contraction n := ⟨t,D,_, (mult_avoid t S).mul hu⟩
  refine ⟨H,?_,⟨⟨?_,?_⟩,?_⟩⟩
  · change D ∉ p
    intro h
    obtain ⟨j,hj,hm⟩ := Ideal.IsPrime.prod_mem_iff.mp (show (∏ j ∈ Sᶜ, L j) ∈ p from h)
    have hn := ht j (Finset.mem_compl.mp hj)
    have ha : avoid t S j ∈ p := (hp.mem_or_mem hm).resolve_left hn
    unfold avoid at ha
    obtain ⟨i,hi,hij⟩ := Ideal.IsPrime.prod_mem_iff.mp ha
    obtain ⟨hx,hy⟩ := mem_origins.mp hi
    have hh : line t i ∈ p := p.add_mem hx (p.mul_mem_left _ hy)
    have := p.add_mem hij hh
    rw [sub_add_cancel] at this
    exact hn this
  · intro j hj
    change avoid t S j * U j = 0
    rw [avoid_zero t hj,zero_mul]
  · intro j hj
    change D - C 1 * (line t j * (avoid t S j * U j)) = 0
    rw [map_one,one_mul,← mul_assoc]
    change D - L j * U j = 0
    rw [he, Finset.prod_eq_zero (f := fun k => L k - L j)
      (show j ∈ Sᶜ from Finset.mem_compl.mpr hj) (sub_self _),sub_zero,sub_self]
  · intro i hi j hj
    exact dvd_trans (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun i => line t j - line t i) hi) (line t j))
      (Finset.dvd_prod_of_mem L (show j ∈ Sᶜ from Finset.mem_compl.mpr hj))

variable {H : Contraction n}

lemma collapse_line (t : Coeff n) {i j : Fin n} (hij : i ≠ j) :
    rename (Word.collapse i j) (includeCoeff r (line t j)) =
      rename (Word.collapse i j) (includeCoeff r (line t i)) := by
  simp [line,x,y,Word.collapse,CRT.merge,hij]

lemma Separates.collapse (h : H.Separates S) {i j : Fin n} (hij : i ≠ j)
    (hcross : (i ∈ S ∧ j ∉ S) ∨ (j ∈ S ∧ i ∉ S)) :
    rename (Word.collapse i j) (includeCoeff r H.D) = 0 := by
  rcases hcross with ⟨hi,hj⟩|⟨hj,hi⟩
  · obtain ⟨F,hF⟩ := h.cross i hi j hj
    rw [hF,map_mul,map_sub,map_mul,map_sub,collapse_line _ hij,sub_self,zero_mul]
  · obtain ⟨F,hF⟩ := h.cross j hj i hi
    rw [hF,map_mul,map_sub,map_mul,map_sub,collapse_line _ hij,sub_self,zero_mul]

end Contraction
end IsoComm.Chart.Row
