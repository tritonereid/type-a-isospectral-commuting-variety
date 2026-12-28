import Proof.BooleanSlice

/-!
# Binary matrices with a bound after simultaneous shear
-/

noncomputable section
namespace IsoComm.BooleanSlice

abbrev Bin (m : ℕ) := Fin m → Bool

variable {m d : ℕ}

def wt (v : Bin m) := (Finset.univ.filter fun i => v i = true).card

def shear (a b : Bool) : ℂ := if a = b then 1 else if b then 1 else 0
def unshear (a b : Bool) : ℂ := if a = b then 1 else if b then -1 else 0

def transform (T : Bin m → Bin m → ℂ) (v w : Bin m) : ℂ :=
  ∑ a, ∑ b, (∏ i, shear (v i) (a i)) * T a b * (∏ i, unshear (b i) (w i))

lemma transform_add (T U : Bin m → Bin m → ℂ) (v w : Bin m) :
    transform (T+U) v w = transform T v w + transform U v w := by
  simp only [transform,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

lemma transform_smul (c : ℂ) (T : Bin m → Bin m → ℂ) (v w : Bin m) :
    transform (c • T) v w = c * transform T v w := by
  simp only [transform,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def admissible (m d : ℕ) : Submodule ℂ (Bin m → Bin m → ℂ) where
  carrier := {T | (∀ v w, wt v ≠ wt w → T v w = 0) ∧
    ∀ v w, wt w > wt v + d → transform T v w = 0}
  zero_mem' := ⟨by simp, by simp [transform]⟩
  add_mem' := by
    intro T U hT hU
    refine ⟨fun v w h => ?_,fun v w h => ?_⟩
    · rw [Pi.add_apply,Pi.add_apply,hT.1 _ _ h,hU.1 _ _ h,add_zero]
    · rw [transform_add,hT.2 _ _ h,hU.2 _ _ h,add_zero]
  smul_mem' := by
    intro c T hT
    refine ⟨fun v w h => ?_,fun v w h => ?_⟩
    · rw [Pi.smul_apply,Pi.smul_apply,hT.1 _ _ h,smul_zero]
    · rw [transform_smul,hT.2 _ _ h,mul_zero]

theorem mem_admissible {T : Bin m → Bin m → ℂ} :
    T ∈ admissible m d ↔ (∀ v w, wt v ≠ wt w → T v w = 0) ∧
      ∀ v w, wt w > wt v + d →
        (∑ a, ∑ b, (∏ i, shear (v i) (a i)) * T a b * (∏ i, unshear (b i) (w i))) = 0 := Iff.rfl

end IsoComm.BooleanSlice
