import Proof.StairHeight
import Proof.StairGuard

/-!
# First deviation in a guarded layer

All surviving terms of maximal initial exponent preserve the layer
weights. At a first deviation an increase in the next height would
select a forbidden alternative or violate an exceptional fixed point.
-/
namespace IsoComm.Chart.Stair.Three

variable {m d : ℕ} {x : Fin 3 → ℕ} {c : Fin m → Fin 3}
    {e : Fin d × Fin 3 ≃ Fin m} {k : Fin d → Fin 3 → ℕ} {V : Finset (Fin d)}

def secure (x : Fin 3 → ℕ) (c : Fin m → Fin 3) (e : Fin d × Fin 3 ≃ Fin m)
    (V : Finset (Fin d)) (σ : Assign 3 d) : Prop :=
  ∀ l ∈ V, (bad x c e l 0 2 → σ l 0 = 0) ∧ (bad x c e l 1 2 → σ l 1 = 1)

variable (h : Ratchet x c e k V)
include h

lemma Ratchet.endpoint {σ : Assign 3 d} (hs : secure x c e V σ)
    {l : Fin d} (hl : l ∈ V) (i j : Fin 3) (hr : risk x c e l i j) :
    σ l i = i ∨ σ l j = j := by
  obtain ⟨h0,h1⟩ := hs l hl
  have h01 : bad x c e l 0 1 → σ l 0 = 0 ∨ σ l 1 = 1 :=
    fun hb => (h.connect l hl hb).imp h0 h1
  fin_cases i <;> fin_cases j
  · exact (lt_irrefl _ hr.1).elim
  · exact h01 (.inl hr)
  · exact Or.inl (h0 (.inl hr))
  · exact (h01 (.inr hr)).symm
  · exact (lt_irrefl _ hr.1).elim
  · exact Or.inl (h1 (.inl hr))
  · exact Or.inr (h0 (.inr hr))
  · exact Or.inr (h1 (.inr hr))
  · exact (lt_irrefl _ hr.1).elim

lemma Ratchet.no_risk (hx : x 0 = 0) {σ : Assign 3 d} (hs : secure x c e V σ)
    (ha : allowed (guard x c e k V) (color e σ)) (he : level k σ + tick 1 = x)
    (l : Fin d) (i : Fin 3) : ¬ risk x c e l i (σ l i) := by
  intro hr
  by_cases hl : l ∈ V
  · have hn : σ l i ≠ i := fun hu => by rw [hu] at hr; exact lt_irrefl _ hr.1
    rcases h.endpoint hs hl i (σ l i) hr with g|g
    · exact hn g
    exact hn ((σ l).injective g)
  have hk := h.fixed_levels hx σ he l (σ l i)
  rw [Equiv.symm_apply_apply] at hk
  apply ha (e (l,i))
  rw [color_apply,mem_guard]
  exact ⟨⟨⟨hk,Or.inl hl⟩,Or.inl hr⟩,by rw [ite_eq_right hl];exact hr.1⟩

lemma Ratchet.lower (hx : x 0 = 0) {σ : Assign 3 d} (hne : σ ≠ 1)
    (ha : allowed (guard x c e k V) (color e σ)) (hs : secure x c e V σ) :
    Lower (level k σ + tick 1,color e σ) (x,c) := by
  rcases h.compare hx σ with hb|he
  · exact Or.inl hb
  rw [he]
  have hn : color e σ ≠ c := fun hg => hne (color_injective e (hg.trans (color_one h.steps).symm))
  obtain ⟨t,hpre,ht⟩ := first_changed hn
  refine lower_step hpre ?_
  obtain ⟨⟨l,i⟩,rfl⟩ := e.surjective t
  have hu := later_step h.steps σ l i hpre
  rw [color_apply,h.steps] at ht ⊢
  apply lt_of_not_ge
  intro hle
  have hl : e (l,i) < e (l,σ l i) := hu.lt_of_ne
    (fun h => ht (congrArg Prod.snd (e.injective h)).symm)
  exact h.no_risk hx hs ha he l i ⟨hl,hle.lt_of_ne (fun h => ht (ht_slot h).symm)⟩

lemma Ratchet.exclude_two {σ : Assign 3 d}
    (ha : allowed (guard x c e k V) (color e σ)) {l : Fin d} (hl : l ∈ V)
    {i : Fin 3} (hi : i < 2) (hb : bad x c e l i 2) : σ l i ≠ 2 := by
  have ht := ha (e (l,i))
  rw [color_apply,mem_guard] at ht
  intro he
  rw [he] at ht
  exact ht ⟨⟨⟨(h.vanish l hl i).trans (h.vanish l hl 2).symm,.inr (.inr rfl)⟩,hb⟩,
    by rw [ite_eq_left hl]; exact hi⟩

lemma Ratchet.secure_of_zero {σ : Assign 3 d}
    (ha : allowed (guard x c e k V) (color e σ)) {l : Fin d} (hl : l ∈ V)
    (hz : σ l 0 = 0) : secure x c e V σ := by
  intro r hr
  have heq : l = r := Finset.card_le_one.mp h.single _ hl _ hr
  subst l
  refine ⟨fun _ => hz,fun hb => ?_⟩
  have hn : σ r 1 ≠ 2 := h.exclude_two ha hr (by decide) hb
  have hn' : σ r 1 ≠ 0 := fun he => (show (1:Fin 3) ≠ 0 by decide)
    ((σ r).injective (he.trans hz.symm))
  omega

lemma Ratchet.secure_of_one {σ : Assign 3 d} {l : Fin d} (hl : l ∈ V)
    (hn : ¬ bad x c e l 0 2) (ho : σ l 1 = 1) : secure x c e V σ := by
  intro r hr
  have heq : l = r := Finset.card_le_one.mp h.single _ hl _ hr
  subst l
  exact ⟨fun h => (hn h).elim,fun _ => ho⟩

end IsoComm.Chart.Stair.Three
