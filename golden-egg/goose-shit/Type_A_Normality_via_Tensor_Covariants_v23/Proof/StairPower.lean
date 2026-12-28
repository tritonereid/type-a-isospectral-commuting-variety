import Proof.StairOrbit

/-!
# Substitution of polynomials symmetric at each level

It suffices to lift all power sums of the variables belonging to a
common level. Averaging over the stabilizer reduces to orbit sums, whose
recursion uses smaller sets of active variables.
-/

noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial
variable {n m : ℕ}

namespace Power

def Can (R : (Fin m → Fin n) → Prop) (P : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ Q : MvPolynomial (Fin m) ℂ, ∀ c, R c → rename c Q = P

variable {R : (Fin m → Fin n) → Prop} {P T : MvPolynomial (Fin n) ℂ}

lemma Can.sub (h : Can R P) (g : Can R T) : Can R (P - T) := by
  obtain ⟨Q,hQ⟩ := h
  obtain ⟨U,hU⟩ := g
  exact ⟨Q - U,fun c hc => by rw [map_sub,hQ c hc,hU c hc]⟩

lemma Can.mul (h : Can R P) (g : Can R T) : Can R (P * T) := by
  obtain ⟨Q,hQ⟩ := h
  obtain ⟨U,hU⟩ := g
  exact ⟨Q * U,fun c hc => by rw [map_mul,hQ c hc,hU c hc]⟩

lemma Can.sum {s : Finset (Fin n)} {F : Fin n → MvPolynomial (Fin n) ℂ}
    (h : ∀ i ∈ s, Can R (F i)) : Can R (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0,fun _ _ => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨Q,hQ⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨U,hU⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ⟨Q + U,fun c hc => by rw [map_add,hQ c hc,hU c hc,Finset.sum_insert hi]⟩

lemma Can.cancel {k : ℕ} (hk : 0 < k) (h : Can R (k • P)) : Can R P := by
  obtain ⟨Q,hQ⟩ := h
  refine ⟨(k : ℂ)⁻¹ • Q,fun c hc => ?_⟩
  rw [map_smul,hQ c hc,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀]
  exact Nat.cast_ne_zero.mpr hk.ne'

lemma can_orb (x : Fin n → ℕ) (hp : ∀ l p : ℕ, Can R (∑ i ∈ fiber x l, X i ^ p))
    (s : Finset (Fin n)) (p : Fin n → ℕ) : Can R (orb x s p) := by
  classical
  induction s using Finset.induction generalizing p with
  | empty => exact ⟨(group x).card • 1,fun _ _ => by simp [orb]⟩
  | @insert k s hk ih =>
    have hpos : 0 < (fiber x (x k) \ s).card :=
      Finset.card_pos.mpr ⟨k,Finset.mem_sdiff.mpr ⟨by simp [fiber],hk⟩⟩
    apply Can.cancel hpos
    rw [recurrence x p hk]
    refine ((hp _ _).mul (ih p)).sub (Can.sum ?_)
    intro j hj
    rw [extra_old x p _ (Finset.mem_inter.mp hj).2]
    exact ih _

def total (x : Fin n → ℕ) (H : MvPolynomial (Fin n ⊕ Fin m) ℂ) :
    MvPolynomial (Fin n ⊕ Fin m) ℂ :=
  ∑ σ ∈ group x, rename (Sum.map σ id) H

lemma total_monomial (x : Fin n → ℕ) (u : Fin n ⊕ Fin m →₀ ℕ) (a : ℂ) (c : Fin m → Fin n) :
    rename (Sum.elim id c) (total x (monomial u a)) =
      (C a * ∏ j, X (c j) ^ u (.inr j)) * orb x Finset.univ (fun i => u (.inl i)) := by
  rw [total,orb,monomial_eq,Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fintype.prod_sum_type,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [map_mul,map_prod,map_pow,rename_C,rename_X,Sum.map_inl,Sum.map_inr,
    Sum.elim_inl,Sum.elim_inr,id_eq]
  ac_rfl

lemma can_total (x : Fin n → ℕ) (hp : ∀ l p : ℕ, Can R (∑ i ∈ fiber x l, X i ^ p))
    (H : MvPolynomial (Fin n ⊕ Fin m) ℂ) :
    ∃ Q : MvPolynomial (Fin m) ℂ, ∀ c, R c →
      rename c Q = rename (Sum.elim id c) (total x H) := by
  induction H using MvPolynomial.induction_on' with
  | monomial u a =>
    obtain ⟨Q,hQ⟩ := can_orb x hp Finset.univ (fun i => u (.inl i))
    refine ⟨(C a * ∏ j, X j ^ u (.inr j)) * Q,fun c hc => ?_⟩
    simp only [map_mul,map_prod,map_pow,rename_C,rename_X,hQ c hc,total_monomial]
  | add P T u v =>
    obtain ⟨Q,hQ⟩ := u
    obtain ⟨U,hU⟩ := v
    refine ⟨Q + U,fun c hc => ?_⟩
    rw [map_add,hQ c hc,hU c hc]
    simp only [total,map_sum,map_add,Finset.sum_add_distrib]

end Power

open Power

theorem symm_subst (x : Fin n → ℕ) (H : MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (h : ∀ σ : Equiv.Perm (Fin n), x ∘ σ = x → rename (Sum.map σ id) H = H)
    (R : (Fin m → Fin n) → Prop)
    (hp : ∀ l p : ℕ, ∃ Q : MvPolynomial (Fin m) ℂ, ∀ c, R c →
      rename c Q = ∑ i ∈ Finset.univ.filter (fun i => x i = l), X i ^ p) :
    ∃ Q : MvPolynomial (Fin m) ℂ, ∀ c, R c → rename c Q = rename (Sum.elim id c) H := by
  have ht : total x H = (group x).card • H := by
    rw [total,← Finset.sum_const]
    exact Finset.sum_congr rfl fun σ hσ => h σ (mem_group.mp hσ)
  obtain ⟨Q,hQ⟩ := can_total (R:=R) x hp H
  refine ⟨((group x).card : ℂ)⁻¹ • Q,fun c hc => ?_⟩
  rw [map_smul,hQ c hc,ht,← Nat.cast_smul_eq_nsmul ℂ,map_smul,inv_smul_smul₀]
  exact Nat.cast_ne_zero.mpr (group_pos x).ne'

end IsoComm.Chart.Stair
