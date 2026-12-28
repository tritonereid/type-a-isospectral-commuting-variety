import Proof.StairQuotient

/-!
# Determinant representatives for paths with ordered initial levels

For each rearrangement within the layers, look at the greatest column
receiving a different quotient. It can receive only smaller quotients.
All other changed columns are smaller and acquire no larger a total.
If all quotients are preserved, the first changed step decides.
-/

namespace IsoComm.Chart.Stair

variable {n d m : ℕ} {x : Fin n → ℕ} {c : Fin m → Fin n}
  {e : Fin d × Fin n ≃ Fin m}

/-- A permutation preserving the values of a monotone function beyond
a cut preserves the upper bound on the values up to the cut. -/
lemma perm_bound (f : Fin n → ℕ) (hf : Monotone f) (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (he : ∀ j, i < j → f (σ j) = f j) (j : Fin n) (hj : j ≤ i) :
    f (σ j) ≤ f i := by
  let F (v : Fin n) := f v - f i
  have hh (v : Fin n) : F v ≤ F (σ v) := by
    rcases le_or_gt v i with hv|hv
    · simp [F, Nat.sub_eq_zero_of_le (hf hv)]
    · simp [F, he v hv]
  by_contra! h
  have hlt : F j < F (σ j) := by
    unfold F
    have := hf hj
    omega
  exact (Finset.sum_lt_sum (s:=Finset.univ) (fun v _ => hh v)
    ⟨j,Finset.mem_univ _,hlt⟩).ne (Equiv.sum_comp σ F).symm

lemma before_of_monotone (k : Fin m → ℕ)
    (hk : ∀ l, Monotone fun i => k (e (l,i))) (σ : Assign n d)
    (hne : ¬ ∀ l j, k (e (l,(σ l).symm j)) = k (e (l,j))) :
    Before (height e k σ) (height e k 1) := by
  classical
  let S := Finset.univ.filter fun j => ∃ l, k (e (l,(σ l).symm j)) ≠ k (e (l,j))
  have hs : S.Nonempty := by
    push Not at hne
    obtain ⟨l,j,h⟩ := hne
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,h⟩⟩
  let i := S.max' hs
  have he (l : Fin d) (j : Fin n) (hj : i < j) : k (e (l,(σ l).symm j)) = k (e (l,j)) := by
    by_contra h
    exact hj.not_ge (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,h⟩))
  have hb (l : Fin d) (j : Fin n) (hj : j ≤ i) : k (e (l,(σ l).symm j)) ≤ k (e (l,i)) :=
    perm_bound _ (hk l) (σ l).symm i (he l) j hj
  have hl : height e k σ i < height e k 1 i := by
    obtain ⟨l,hl⟩ := (Finset.mem_filter.mp (S.max'_mem hs)).2
    exact Finset.sum_lt_sum (fun l _ => hb l i le_rfl)
      ⟨l,Finset.mem_univ _,(hb l i le_rfl).lt_of_ne hl⟩
  refine ⟨i,(encoded_lt _ _ _ _).mpr (.inl hl),?_⟩
  intro j hj
  rcases lt_trichotomy j i with h|h|h
  · have hu : height e k σ j ≤ height e k 1 i :=
      Finset.sum_le_sum fun l _ => hb l j h.le
    apply (encoded_lt _ _ _ _).mpr
    exact hu.lt_or_eq.imp_right (fun ht => ⟨ht,h⟩)
  · subst j
    exact (hj.not_ge ((encoded_lt _ _ _ _).mpr (.inl hl)).le).elim
  · have hu : height e k σ j = height e k 1 j :=
      Finset.sum_congr rfl fun l _ => he l j h
    exact (hj.ne (congrArg (fun u => n*u+j.val) hu.symm)).elim

theorem realize_monotone (hc : ∀ i, degree c i = d) (hx : Monotone x) :
    Realize d (x,c) := by
  obtain ⟨e,he⟩ := layers x c hc
  have he' (l i) := (he l i).1
  cases Nat.eq_zero_or_pos d with
  | inl h =>
    subst d
    refine realize_of_assignment e 0 x (color_one he') (by rw [height_zero,zero_add]) ?_
    intro σ hs _
    exact (hs (funext fun l => Fin.elim0 l)).elim
  | inr hd =>
    have ht := weight_total x hd hc he'
    refine realize_of_assignment e (weight d x c) 0 (color_one he') (by rw [add_zero,ht]) ?_
    intro σ hs ha
    rw [add_zero]
    by_cases hh : ∀ l j, weight d x c (e (l,(σ l).symm j)) = weight d x c (e (l,j))
    · have hh' : height e (weight d x c) σ = x := by
        refine Eq.trans ?_ ht
        exact funext fun j => Finset.sum_congr rfl fun l _ => hh l j
      rw [hh']
      apply lower_of_levels he' σ hs ha
      intro l i
      have hu := hh l (σ l i)
      rw [Equiv.symm_apply_apply] at hu
      rw [← level_identity he,← level_identity he,← hu]
    · left
      have hb := before_of_monotone (e:=e) (weight d x c)
        (fun l _ _ h => weight_mono hc he l (hx h)) σ hh
      rwa [ht] at hb

end IsoComm.Chart.Stair
