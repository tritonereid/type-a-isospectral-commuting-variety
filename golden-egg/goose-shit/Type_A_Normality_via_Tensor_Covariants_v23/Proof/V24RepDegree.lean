import Proof.V24RepOrbit

/-! # Nonzero homogeneous components detected by polarization -/

noncomputable section
namespace IsoComm.V23.RationalGL
open Matrix Module Cov
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

open Cov.Polar

lemma other_degree (m d : ℕ) (h : d ≠ m) :
    extract ℂ m (fun t => (∑ i, t i) ^ d) = 0 := by
  have hp : (fun t : Fin m → ℂ => (∑ i, t i) ^ d) =
      ∑ σ : Fin d → Fin m, (fun t => ∏ i, t (σ i)) := by
    funext t
    rw [Finset.sum_apply, ← Fintype.prod_sum (fun _ : Fin d => fun j : Fin m => t j)]
    simp
  rw [hp,map_sum]
  refine Finset.sum_eq_zero (fun σ _ => ?_)
  rw [extract_prod,ite_eq_right]
  intro hσ
  exact h (by simpa using Fintype.card_congr (Equiv.ofBijective σ hσ))

lemma detect_degree (p : Polynomial ℂ) (m : ℕ) (h : m ∈ p.support) :
    extract ℂ m (fun t => p.eval (∑ i, t i)) ≠ 0 := by
  have he : (fun t : Fin m → ℂ => p.eval (∑ i, t i)) =
      ∑ d ∈ p.support, p.coeff d • (fun t => (∑ i, t i) ^ d) := by
    funext t
    rw [Finset.sum_apply,Polynomial.eval_eq_sum,Polynomial.sum]
    rfl
  rw [he,map_sum,Finset.sum_eq_single_of_mem m h,map_smul,smul_eq_mul]
  · exact mul_ne_zero (Polynomial.mem_support_iff.mp h) extract_pow_ne_zero
  · intro d _ hd
    rw [map_smul,other_degree m d hd,smul_zero]

theorem some_degree {F : Mat n ℂ → Dual ℂ W} (hF : Regular ℂ F) (x : W)
    (hx : F 1 x ≠ 0) :
    ∃ (d : ℕ) (Q : (Fin d → Mat n ℂ) →ₘₗ[ℂ] Dual ℂ W),
      Represents F Q ∧ Q (fun _ => 1) x ≠ 0 := by
  let l := Module.Dual.eval ℂ W x
  obtain ⟨p,hp⟩ := hF.on_line 0 1 l
  simp only [zero_add] at hp
  have hn : p ≠ 0 := by
    intro hz
    apply hx
    change l (F 1) = 0
    simpa [hz] using (hp 1).symm
  obtain ⟨d,hd⟩ := Polynomial.support_nonempty.mpr hn
  obtain ⟨Q,hQ⟩ := exists_form d hF
  refine ⟨d,Q,hQ,?_⟩
  change l (Q _) ≠ 0
  rw [hQ]
  simpa only [hp,Finset.sum_smul] using detect_degree p d hd

end IsoComm.V23.RationalGL
