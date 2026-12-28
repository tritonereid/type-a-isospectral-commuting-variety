import Proof.ThreeRestriction

/-!
# Faithfulness of normalized evaluation on a fixed multidegree
-/

noncomputable section
namespace IsoComm.Three
open MvPolynomial Chart

variable {d : ℕ} {P Q : H}

abbrev Values := VarsR 3 3 → ℂ

def stretchValues (v : Values) (j : Fin 3) (a : ℂ) : Values :=
  fun s => a ^ columnWeight 3 3 s j * v s

theorem SlotDegree.eval_stretch (h : SlotDegree d P) (v : Values) (j : Fin 3) (a : ℂ) :
    eval (stretchValues v j a) P = a ^ d * eval v P := by
  have he : aeval (R := ℂ) (stretchValues v j a) =
      (aeval v).comp (aeval (colRescale j a)) := by
    apply MvPolynomial.algHom_ext
    intro s
    rw [aeval_X,AlgHom.comp_apply,aeval_X,colRescale,map_mul,aeval_C,aeval_X]
    rfl
  rw [← aeval_eq_eval,he,AlgHom.comp_apply,colRescale_of_weight h,map_mul,aeval_eq_eval,eval_C]

def valuesAt (v : Values) (i : Fin 4) (j : Fin 3) : ℂ :=
  ![v (.inl (1,j)),v (.inr (.inl j)),v (.inr (.inr j)),v (.inl (2,j))] i

def sample4 (v : Values) : EV 4 → ℂ :=
  point (fun i => valuesAt v i 0 - valuesAt v i 2)
    (fun i => valuesAt v i 1 - valuesAt v i 2) ![valuesAt v 1 2,valuesAt v 2 2]

theorem sample4_eval (v : Values) (hv : ∀ j, v (.inl (0,j)) = 1) (P : H) :
    eval v P = eval (sample4 v)
      (normal (C (v (.inl (1,2)))) (C (v (.inl (2,2)))) P) := by
  have he : aeval (R := ℂ) v = (aeval (sample4 v)).comp
      (normal (C (v (.inl (1,2)))) (C (v (.inl (2,2))))) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩ | (j | j))
    · fin_cases i <;> fin_cases j <;>
        simp [sample4,point,normalVar,selectRow,valuesAt,x,y,hv]
    · fin_cases j <;> simp [sample4,point,normalVar,selectRow,valuesAt,x,y,z]
    · fin_cases j <;> simp [sample4,point,normalVar,selectRow,valuesAt,x,y,z]
  rw [← aeval_eq_eval,he,AlgHom.comp_apply,aeval_eq_eval]

theorem slot_ext (hP : SlotDegree d P) (hQ : SlotDegree d Q)
    (h : ∀ t s : ℂ, normal (C t) (C s) P = normal (C t) (C s) Q) : P = Q := by
  let c (j : Fin 3) : H := X (.inl (0,j))
  have hc : ∏ j, c j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _
  apply mul_left_cancel₀ hc
  apply MvPolynomial.funext
  intro v
  rw [map_mul,map_mul,map_prod]
  by_cases hv : ∀ j, v (.inl (0,j)) ≠ 0
  · congr 1
    let u j := (v (.inl (0,j)))⁻¹
    let v' := stretchValues (stretchValues (stretchValues v 0 (u 0)) 1 (u 1)) 2 (u 2)
    have hn (j : Fin 3) : v' (.inl (0,j)) = 1 := by
      fin_cases j <;> simp [v',u,stretchValues,columnWeight,hv]
    have he : eval v' P = eval v' Q := by
      rw [sample4_eval v' hn P,sample4_eval v' hn Q,h]
    unfold v' at he
    simp only [hP.eval_stretch,hQ.eval_stretch] at he
    have hu (j) : u j ^ d ≠ 0 := pow_ne_zero _ (inv_ne_zero (hv j))
    exact mul_left_cancel₀ (hu 0) (mul_left_cancel₀ (hu 1) (mul_left_cancel₀ (hu 2) he))
  · push Not at hv
    obtain ⟨j,hj⟩ := hv
    have hz : ∏ k, eval v (c k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [show c j = _ from rfl,eval_X,hj])
    rw [hz,zero_mul,zero_mul]

end IsoComm.Three
