import Proof.WordCompat
import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Regularity of second coordinates for bounded words

Distinct variables form a weakly regular sequence on the coefficient
ring. The word basis transfers this to each bounded module.
-/

noncomputable section
open MvPolynomial RingTheory.Sequence
namespace IsoComm.Chart.Word
variable {n : ℕ}

def kill (L : List (Fin n)) : CRT.Ring n →ₐ[ℂ] CRT.Ring n :=
  aeval fun i => if i ∈ L then 0 else X i

@[simp] theorem kill_X (L : List (Fin n)) (i : Fin n) :
    kill L (X i) = if i ∈ L then 0 else X i := aeval_X _ _

theorem kill_mem (L : List (Fin n)) (P : CRT.Ring n) :
    P ∈ Ideal.ofList (L.map (X (R := ℂ))) ↔ kill L P = 0 := by
  let I : Ideal (CRT.Ring n) := Ideal.ofList (L.map (X (R := ℂ)))
  constructor
  · suffices h : I ≤ RingHom.ker (kill L).toRingHom from fun hp => h hp
    apply Ideal.span_le.mpr
    intro Q hQ
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hQ
    change kill L (X i) = 0
    simp [hi]
  intro hp
  suffices h : P - kill L P ∈ I by rwa [hp,sub_zero] at h
  clear hp
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [show kill L (C c) = C c from (kill L).commutes c,sub_self]
    exact I.zero_mem
  | add P Q h g => rw [map_add, add_sub_add_comm]; exact I.add_mem h g
  | mul_X P i h =>
    rw [map_mul,kill_X]
    by_cases hi : i ∈ L
    · rw [ite_eq_left hi,mul_zero,sub_zero]
      exact I.mul_mem_left _ (Ideal.subset_span (List.mem_map.mpr ⟨i,hi,rfl⟩))
    · rw [ite_eq_right hi, ← sub_mul]
      exact I.mul_mem_right _ h

lemma get_notin_take {L : List (Fin n)} (h : L.Nodup) {i : ℕ} (hi : i < L.length) :
    L[i] ∉ L.take i := by
  intro ho
  obtain ⟨j,hj,he⟩ := List.mem_take_iff_getElem.mp ho
  have := h.getElem_inj_iff.mp he
  omega

theorem regular_y (L : List (Fin n)) (h : L.Nodup) :
    IsWeaklyRegular (CRT.Ring n) (L.map (X (R := ℂ))) := by
  constructor
  intro i hi
  rw [List.getElem_map, ← List.map_take]
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro P hp
  rw [Ideal.smul_eq_mul, Ideal.mul_top,kill_mem] at hp ⊢
  rw [smul_eq_mul,map_mul,kill_X,ite_eq_right (get_notin_take h (by simpa using hi))] at hp
  exact (mul_eq_zero.mp hp).resolve_left (X_ne_zero _)

theorem regular_space (r D : ℕ) (L : List (Fin n)) (h : L.Nodup) :
    IsWeaklyRegular (space n r D) (L.map (X (R := ℂ))) := by
  let _ := free n r D
  apply ((TensorProduct.lid (CRT.Ring n) (space n r D)).isWeaklyRegular_congr _).mp
  exact (regular_y L h).isWeaklyRegular_rTensor

end IsoComm.Chart.Word
