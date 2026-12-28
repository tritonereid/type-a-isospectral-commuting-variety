import Proof.V19CovStrictRigidity

/-!
# The linearized commutator in a cyclic frame

Adding a rank-one term with prescribed first factor makes the
linearization onto. A monomial moves from a column to a row, one
commutator at a time.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Smooth
open Matrix Module LinearMap
open scoped Classical
variable {L : Type*} [Field L] {m n : ℕ}

abbrev Mat (L : Type*) (m : ℕ) := Matrix (Fin m) (Fin m) L
abbrev Vec (L : Type*) (m : ℕ) := Fin m → L

def lin (X Y : Mat L m) (v : Vec L m) :
    (Mat L m × Mat L m × Vec L m) →ₗ[L] Mat L m where
  toFun t := t.1 * Y - Y * t.1 + (X * t.2.1 - t.2.1 * X) + vecMulVec v t.2.2
  map_add' t u := by
    simp only [Prod.fst_add,Prod.snd_add,add_mul,mul_add,vecMulVec_add]
    abel
  map_smul' c t := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_mul_assoc,mul_smul_comm,vecMulVec_smul,
      RingHom.id_apply,smul_add,smul_sub]

variable {X Y : Mat L m} {v : Vec L m} {c : ℕ → ℕ → Vec L m}

lemma lin_surj (hx : ∀ p q, X *ᵥ c p q = c (p+1) q) (hy : ∀ p q, Y *ᵥ c p q = c p (q+1))
    (hc : ∀ j : Fin m, ∃ p q, c p q = Pi.single j 1) :
    Function.Surjective (lin X Y (c 0 0)) := by
  let E := LinearMap.range (lin X Y (c 0 0))
  have h (p q : ℕ) (w : Vec L m) : vecMulVec (c p q) w ∈ E := by
    induction p generalizing w with
    | zero =>
      induction q generalizing w with
      | zero => exact ⟨(0,0,w),by simp [lin]⟩
      | succ q ih =>
        have hh : vecMulVec (c 0 (q+1)) w - vecMulVec (c 0 q) (w ᵥ* Y) ∈ E := by
          refine ⟨(-vecMulVec (c 0 q) w,0,0),?_⟩
          simp only [lin,coe_mk,AddHom.coe_mk,neg_mul,mul_neg,mul_vecMulVec,vecMulVec_mul,hy,
            mul_zero,zero_mul,vecMulVec_zero]
          abel
        simpa only [sub_add_cancel] using E.add_mem hh (ih (w ᵥ* Y))
    | succ p ih =>
      have hh : vecMulVec (c (p+1) q) w - vecMulVec (c p q) (w ᵥ* X) ∈ E := by
        refine ⟨(0,vecMulVec (c p q) w,0),?_⟩
        simp [lin,mul_vecMulVec,vecMulVec_mul,hx]
      simpa only [sub_add_cancel] using E.add_mem hh (ih (w ᵥ* X))
  intro M
  change M ∈ E
  have he : M = ∑ j, vecMulVec (Pi.single j 1 : Vec L m) (M.row j) := by
    ext i k : 1
    simp [Matrix.sum_apply,vecMulVec_apply,Pi.single_apply]
  rw [he]
  exact E.sum_mem fun j _ => by obtain ⟨p,q,e⟩ := hc j; rw [← e]; exact h _ _ _

lemma lin_dimension (hx : ∀ p q, X *ᵥ c p q = c (p+1) q) (hy : ∀ p q, Y *ᵥ c p q = c p (q+1))
    (hc : ∀ j : Fin m, ∃ p q, c p q = Pi.single j 1) :
    finrank L (LinearMap.ker (lin X Y (c 0 0))) = m*m + m := by
  have h := (lin X Y (c 0 0)).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (lin_surj hx hy hc),finrank_top] at h
  simp only [Mat,Vec,finrank_prod,finrank_pi,finrank_matrix,Fintype.card_fin,
    finrank_self,mul_one] at h
  exact Nat.add_left_cancel h

end IsoComm.V19.Hilb.Smooth
