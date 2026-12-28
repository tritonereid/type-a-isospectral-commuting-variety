import Proof.StairLevel

/-!
# Generation in the signed component of the polarized space

A highest initial exponent of a signed polynomial must be monotone.
Realize all words at that level simultaneously and subtract. The signed
remainder has strictly smaller initial exponents, so descent terminates.
-/
noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial Equiv

variable {n m d : ℕ} {x : Fin n → ℕ} {P : PolyR n m}

lemma before_swap {i j : Fin n} (hij : i < j) (h : x j < x i) :
    Before x (x ∘ Equiv.swap i j) := by
  refine ⟨j,ht_lt.mpr (by simpa using h),?_⟩
  intro k hk
  by_cases hi : k = i
  · subst k
    simp only [ht,Function.comp_apply,Equiv.swap_apply_right]
    exact Nat.add_lt_add_left hij _
  by_cases hj : k = j
  · subst k
    have hh := ht_lt.mp hk
    rw [Function.comp_apply,Equiv.swap_apply_right] at hh
    exact (h.asymm hh).elim
  have hh := ht_lt.mp hk
  rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hi hj] at hh
  exact (lt_irrefl _ hh).elim

lemma Skew.monotone {g : Fin m → Fin n} (he : Skew d P)
    (hb : Band d x P) (hn : slice (x,g) P ≠ 0) : Monotone x := by
  obtain ⟨S,F,rfl,hS⟩ := hb
  have hh (τ : Perm (Fin n)) : ¬ Before x (x ∘ τ.symm) := by
    intro hu
    have ht : moveIdx τ (x,g) ∈ S := by
      by_contra h
      apply hn
      apply rename_injective _ τ.injective
      rw [← slice_permute,he τ,slice_const,slice_poly,ite_eq_right_iff.mpr (fun hh => (h hh).elim),mul_zero,map_zero]
    rcases (hS _ ht).2 with h|h
    · exact before_ne hu h.symm
    · exact before_ne (hu.trans h) rfl
  intro i j hij
  rcases hij.lt_or_eq with h|rfl
  · exact le_of_not_gt fun hl => hh (Equiv.swap i j) (before_swap h hl)
  · exact le_rfl

lemma band_of_largest {S : Finset (Idx n m)} (F : Idx n m → Y n)
    (hs : ∀ z ∈ S, ∀ i, degree z.2 i = d) {a : Idx n m}
    (hl : ∀ z ∈ S, z ≠ a → Lower z a) : Band d a.1 (poly S F) := by
  refine ⟨S,F,rfl,fun z hz => ⟨hs z hz,?_⟩⟩
  by_cases h : z = a
  · exact Or.inl (by rw [h])
  exact (hl z hz h).elim Or.inr (fun h => Or.inl h.1)

theorem sign_generation {S : Finset (Idx n m)} {F : Idx n m → Y n}
    (hd : 0 < d) (hp : PairDivisible d (poly S F))
    (hs : ∀ z ∈ S, ∀ i, degree z.2 i = d) (he : Skew d (poly S F)) :
    Generated d (poly S F) := by
  suffices main : ∀ a : Idx n m, ∀ P : PolyR n m, Band d a.1 P → slice a P ≠ 0 →
      PairDivisible d P → Skew d P → Generated d P by
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,poly,Finset.sum_empty]; exact .zero _
    obtain ⟨a,_,hl⟩ := largest h
    obtain ⟨T,G,hT,ht,_,hn⟩ := (band_of_largest F hs hl).trim
    rcases T.eq_empty_or_nonempty with h|h
    · rw [hT,h,poly,Finset.sum_empty]; exact .zero _
    obtain ⟨b,hb,hlb⟩ := largest h
    refine main b _ ?_ (hn b hb) hp he
    rw [hT]
    exact band_of_largest G ht hlb
  intro a
  induction a using (lower_wf n m).induction with
  | h a ih =>
    intro P hb hn hp he
    have hx : Monotone a.1 := he.monotone (g:=a.2) hb hn
    obtain ⟨Q,hbQ,hgQ,heQ,hQ⟩ := skew_level hd hx hb hp he
    have hrest : Generated d (P-Q) := by
      obtain ⟨T,G,hT,ht,hu,hn'⟩ := (hb.sub hbQ).trim
      rcases T.eq_empty_or_nonempty with h|h
      · rw [hT,h,poly,Finset.sum_empty]; exact .zero _
      obtain ⟨b,hb',hlb⟩ := largest h
      have hl : Lower b a := by
        rcases hu b hb' with h|h
        · exfalso
          apply hn' b hb'
          have hh : b = (a.1,b.2) := Prod.ext h rfl
          conv_lhs => rw [hh]
          rw [slice_sub,hQ,sub_self]
        exact Or.inl h
      refine ih b hl _ ?_ (hn' b hb') (pair_sub hp hgQ.pair) (he.sub heQ)
      rw [hT]
      exact band_of_largest G ht hlb
    simpa only [sub_add_cancel] using hrest.add hgQ

end IsoComm.Chart.Stair
