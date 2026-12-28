import Proof.StairPower
import Proof.StairSorted

/-!
# Recovering the power sums from the steps

For threshold L+1, use the layer of remainder L mod d. Its quotient
in a column exceeds L/d exactly when the initial level exceeds L.
Rearrangements preserving the total profile preserve each layer's
quotients. Thus each threshold power sum is a step polynomial.
-/
noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial

variable {n d m : ℕ} {x : Fin n → ℕ} {c : Fin m → Fin n}
  {e : Fin d × Fin n ≃ Fin m}

lemma weight_fixed (hd : 0 < d) (hc : ∀ i, degree c i = d) (hx : Monotone x)
    (he : ∀ l i, c (e (l,i)) = i ∧ Ht x c (e (l,i)).val i % d = l.val)
    (σ : Assign n d) (hs : height e (weight d x c) σ = x) (l : Fin d) (i : Fin n) :
    weight d x c (e (l,σ l i)) = weight d x c (e (l,i)) := by
  have hh : ∀ l j, weight d x c (e (l,(σ l).symm j)) = weight d x c (e (l,j)) := by
    by_contra hn
    have hb := before_of_monotone (e:=e) (weight d x c)
      (fun l _ _ h => weight_mono hc he l (hx h)) σ hn
    rw [hs,weight_total x hd hc (fun l j => (he l j).1)] at hb
    obtain ⟨j,hj,_⟩ := hb
    exact hj.false
  simpa only [Equiv.symm_apply_apply] using (hh l (σ l i)).symm

lemma weight_threshold (hd : 0 < d) (hc : ∀ i, degree c i = d)
    (he : ∀ l i, c (e (l,i)) = i ∧ Ht x c (e (l,i)).val i % d = l.val)
    (L : ℕ) (i : Fin n) :
    L < x i ↔ L / d < weight d x c (e (⟨L % d,Nat.mod_lt L hd⟩,i)) := by
  let l : Fin d := ⟨L % d,Nat.mod_lt L hd⟩
  have hi := Ht_step_bounds x c hc (e (l,i))
  rw [(he l i).1,← level_identity he] at hi
  have ht : d * (L / d) + l.val = L := Nat.div_add_mod L d
  change L < x i ↔ L / d < weight d x c (e (l,i))
  constructor
  · intro h
    by_contra! hk
    have := Nat.mul_le_mul_left d hk
    omega
  · intro h
    have hu := Nat.mul_le_mul_left d (show L / d + 1 ≤ weight d x c (e (l,i)) from h)
    rw [Nat.mul_add,Nat.mul_one] at hu
    omega

lemma threshold_subst (hd : 0 < d) (hc : ∀ i, degree c i = d) (hx : Monotone x)
    (he : ∀ l i, c (e (l,i)) = i ∧ Ht x c (e (l,i)).val i % d = l.val) (L p : ℕ) :
    ∃ Q : MvPolynomial (Fin m) ℂ, ∀ σ : Assign n d, height e (weight d x c) σ = x →
      rename (color e σ) Q = ∑ i ∈ Finset.univ.filter (fun i => L ≤ x i), X i ^ p := by
  obtain ⟨l,hl⟩ : ∃ l : Fin d, ∀ σ : Assign n d, height e (weight d x c) σ = x →
      ∀ i, L ≤ x i ↔ L ≤ x (σ l i) := by
    cases L with
    | zero => exact ⟨⟨0,hd⟩,fun _ _ _ => by simp⟩
    | succ L =>
      refine ⟨⟨L % d,Nat.mod_lt L hd⟩,fun σ hs i => ?_⟩
      simp only [Nat.succ_le_iff,weight_threshold hd hc he,weight_fixed hd hc hx he σ hs]
  refine ⟨∑ i ∈ Finset.univ.filter (fun i => L ≤ x i), X (e (l,i)) ^ p,fun σ hs => ?_⟩
  simp only [map_sum,map_pow,rename_X,color_apply]
  refine Finset.sum_equiv (σ l) ?_ (fun _ _ => rfl)
  intro i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,hl σ hs i]

theorem power_subst (hd : 0 < d) (hc : ∀ i, degree c i = d) (hx : Monotone x)
    (he : ∀ l i, c (e (l,i)) = i ∧ Ht x c (e (l,i)).val i % d = l.val)
    (H : MvPolynomial (Fin n ⊕ Fin m) ℂ)
    (h : ∀ σ : Equiv.Perm (Fin n), x ∘ σ = x → rename (Sum.map σ id) H = H) :
    ∃ Q : MvPolynomial (Fin m) ℂ, ∀ σ : Assign n d, height e (weight d x c) σ = x →
      rename (color e σ) Q = rename (Sum.elim id (color e σ)) H := by
  let R (g : Fin m → Fin n) := ∃ σ : Assign n d, height e (weight d x c) σ = x ∧ color e σ = g
  suffices hQ : ∃ Q : MvPolynomial (Fin m) ℂ, ∀ g, R g →
      rename g Q = rename (Sum.elim id g) H by
    obtain ⟨Q,hQ⟩ := hQ
    exact ⟨Q,fun σ hs => hQ _ ⟨σ,hs,rfl⟩⟩
  apply symm_subst x H h
  intro L p
  obtain ⟨Q,hQ⟩ := threshold_subst hd hc hx he L p
  obtain ⟨T,hT⟩ := threshold_subst hd hc hx he (L+1) p
  refine ⟨Q - T,?_⟩
  rintro g ⟨σ,hs,rfl⟩
  rw [map_sub,hQ σ hs,hT σ hs,Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> first | omega | simp

end IsoComm.Chart.Stair
