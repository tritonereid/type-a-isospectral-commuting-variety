import Proof.Socle
import Proof.WordRegular

/-!
# Only three second coordinates are needed

Regularity of a list of three coordinates implies simultaneous cancellation
of the two differences. The first entry accounts for translations. This
reduction uses no flatness in the remaining coordinates.
-/

noncomputable section
open MvPolynomial RingTheory.Sequence
open scoped Pointwise
namespace IsoComm.Chart.Row
open Translation

variable {n r d : ℕ} {i j k : Fin n}

def Triple (n r d : ℕ) : Prop :=
  ∃ i j k : Fin n, i ≠ j ∧ IsWeaklyRegular (generated n r d) [second i,second j,second k]

theorem regular_cancel (h : IsWeaklyRegular (generated n r d) [second i,second j,second k])
    (U V : generated n r d) (he : (second k - second i) • U = (second j - second i) • V) :
    ∃ W : generated n r d, (vertical n r d).shift (-second i) U = (second j - second i) • W := by
  have hk := h.regular_mod_prev 2 (by simp)
  change IsSMulRegular ((generated n r d) ⧸
    (Ideal.ofList [second i,second j] • ⊤ : Submodule (Coeff n) (generated n r d))) (second k) at hk
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hk
  simp only [Ideal.ofList_cons_smul,Ideal.ofList_nil,Submodule.bot_smul,sup_bot_eq] at hk
  have hu : second k • U = second i • (U-V) + second j • V := by
    erw [sub_smul _ _ U,sub_smul _ _ V] at he
    erw [sub_eq_iff_eq_add.mp he,smul_sub (second i) U V]
    abel
  have hs := hk U (by
    rw [hu]
    exact Submodule.mem_sup.mpr
      ⟨_,Submodule.smul_mem_pointwise_smul (U-V) _ _ Submodule.mem_top,
       _,Submodule.smul_mem_pointwise_smul V _ _ Submodule.mem_top,rfl⟩)
  obtain ⟨A,hA,B,hB,hAB⟩ := Submodule.mem_sup.mp hs
  obtain ⟨S,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hA
  obtain ⟨T,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hB
  refine ⟨(vertical n r d).shift (-second i) T,?_⟩
  rw [← hAB,Action.shift_add,vertical_second,vertical_second,add_neg_cancel,zero_smul,zero_add,
    sub_eq_add_neg]

lemma vertical_diff (t : Coeff n) (i j : Fin n) (P : generated n r d) :
    (vertical n r d).shift t ((second j-second i) • P) =
      (second j-second i) • (vertical n r d).shift t P := by
  apply Subtype.ext
  change translateY _ ((second j-second i) • P.val) = (second j-second i) • translateY _ P.val
  rw [smul_eq,smul_eq,map_mul,map_sub,include_second,include_second]
  simp [y,translateYVar]

theorem shift_formula (U : generated n r d) (i : Fin n) :
    ∃ S : Finset ℕ, U =
      ∑ j ∈ S, (basis S j).eval₂ C (second i) •
        (vertical n r d).shift (-second i) ((vertical n r d).shift (C (node j)) U) := by
  let A := vertical n r d
  let B (s : VarsR n r) := A.move (-second i) (X s)
  let F := ray B A.direction U.val
  have h1 : F.eval (includeCoeff r (second i)) = U.val := by
    unfold F
    rw [eval_ray]
    have he : aeval (R := ℂ) (fun s => B s + includeCoeff r (second i) * A.direction s) =
        AlgHom.id ℂ (PolyR n r) := by
      apply MvPolynomial.algHom_ext
      intro s
      rw [aeval_X]
      change A.move _ (X s) + _ = X s
      rw [A.formula,map_neg,neg_mul,add_assoc,neg_add_cancel,add_zero]
    rw [he];rfl
  have h2 (j : ℕ) : F.eval (C (node j)) = (A.shift (-second i) (A.shift (C (node j)) U)).val := by
    unfold F
    rw [eval_ray]
    have he : aeval (R := ℂ) (fun s => B s + C (node j) * A.direction s) =
        (A.move (-second i)).comp (A.move (C (node j))) := by
      apply MvPolynomial.algHom_ext
      rintro (z|a|b) <;>
        simp [A,B,vertical,translateYVar,add_assoc]
    rw [he];rfl
  obtain ⟨S,hS⟩ := interpolate F
  refine ⟨S,Subtype.ext ?_⟩
  have he := hS (second i)
  rw [h1] at he
  simp only [h2] at he
  simp only [Submodule.coe_sum,SetLike.val_smul]
  exact he

theorem cancel_y_diff (h : IsWeaklyRegular (generated n r d) [second i,second j,second k])
    (U V : generated n r d) (he : (second k - second i) • U = (second j - second i) • V) :
    ∃ W : generated n r d, U = (second j - second i) • W := by
  let A := vertical n r d
  obtain ⟨S,hS⟩ := shift_formula U i
  have hc (l : ℕ) :
      ∃ W : generated n r d,
        A.shift (-second i) (A.shift (C (node l)) U) = (second j - second i) • W := by
    apply regular_cancel h _ (A.shift (C (node l)) V)
    unfold A
    rw [← vertical_diff,← vertical_diff,he]
  choose W hW using hc
  refine ⟨∑ l ∈ S, (basis S l).eval₂ C (second i) • W l,?_⟩
  apply hS.trans
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    unfold A at hW
    rw [hW,smul_comm]

theorem Triple.noSocle (h : Triple n r d) : NoSocle n r d := by
  obtain ⟨i,j,k,hij,hreg⟩ := h
  intro Q _ _ ha
  let U : generated n r d := ⟨(second j - second i) • Q,ha false j i⟩
  let V : generated n r d := ⟨(second k - second i) • Q,ha false k i⟩
  obtain ⟨W,hw⟩ := cancel_y_diff hreg U V
    (Subtype.ext (smul_comm (second k-second i) (second j-second i) Q))
  have he : (second j-second i) • Q = (second j-second i) • W.val := congrArg Subtype.val hw
  have hn : includeCoeff r (second j - second i) ≠ 0 := by
    rw [map_sub,include_second,include_second]
    exact sub_ne_zero.mpr (X_injective.ne (by simp [hij.symm]))
  rw [smul_eq,smul_eq] at he
  rw [mul_left_cancel₀ hn he]
  exact W.property

theorem triple_of_yRegular (hn : 3 ≤ n) (h : YRegular n r d) : Triple n r d := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  exact ⟨i,j,k,by simp [i,j],h [i,j,k] (by simp [i,j,k])⟩

theorem interpolation_one_iff_triple (r : ℕ) :
    (∀ n, Interpolation n r 1) ↔ ∀ n, 3 < n → Triple n r 1 := by
  exact ⟨fun h n hn => triple_of_yRegular hn.le (interpolation_regular (h n)),
    fun h => (interpolation_iff_noSocle r 1).mpr (fun n hn => (h n hn).noSocle)⟩

theorem theorem11_of_triple
    (h : ∀ n, 3 < n → ∀ d, Triple n n (d+1)) : Theorem11 :=
  theorem11_of_noSocle fun n hn d => (h n hn d).noSocle

end IsoComm.Chart.Row
