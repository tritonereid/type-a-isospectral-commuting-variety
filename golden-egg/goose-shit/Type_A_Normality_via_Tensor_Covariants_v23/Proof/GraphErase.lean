import Proof.Polygraph

/-!
# Removing dummy entries of an injective assignment

Given an interpolant for injective assignments on S augmented by a dummy
position, sum its values over the available labels. The unrestricted sum
minus the sum over S is itself a test polynomial. Division by the number
of available labels removes the dummy position.
-/

noncomputable section
namespace IsoComm.Coloring.Partition
open Equiv Chart.Row MvPolynomial

variable {n m k : ℕ}

def relocate (e : Fin k → Fin n ⊕ Fin m) :
    TestPoly n k →ₐ[ℂ] TestPoly n m :=
  rename (Sum.elim Sum.inl (Sum.elim
    (fun t => Sum.map Sum.inl Sum.inl (e t)) (fun t => Sum.map Sum.inr Sum.inr (e t))))

lemma pull_relocate (g : Fin m → Fin n) (e : Fin k → Fin n ⊕ Fin m)
    (H : TestPoly n k) :
    pull g (relocate e H) = pull (Sum.elim id g ∘ e) H := by
  rw [relocate,pull,rename_rename,pull]
  congr 2
  funext k
  rcases k with z|t|t
  · rfl
  · cases he : e t <;> simp [he]
  · cases he : e t <;> simp [he]

def replace (t : Fin m) (q : Fin n ⊕ Fin m) : TestPoly n m →ₐ[ℂ] TestPoly n m :=
  relocate (Function.update Sum.inr t q)

lemma pull_replace (g : Fin m → Fin n) (t : Fin m) (q : Fin n ⊕ Fin m) (H : TestPoly n m) :
    pull g (replace t q H) = pull (Function.update g t (Sum.elim id g q)) H := by
  rw [replace,pull_relocate]
  congr 2
  funext s
  by_cases hs : s = t <;> simp [hs]

lemma update_injective {g : Fin m → Fin n} {S : Finset (Fin m)} {t : Fin m}
    {i : Fin n} (hg : Set.InjOn g ↑S) (ht : t ∉ S) (hi : i ∉ S.image g) :
    Set.InjOn (Function.update g t i) ↑(insert t S) := by
  have hn (s) (hs : s ∈ S) : s ≠ t := fun h => ht (h ▸ hs)
  intro s hs₀ z hz₀
  rcases Finset.mem_insert.mp hs₀ with hs|hs <;>
    rcases Finset.mem_insert.mp hz₀ with hz|hz
  · exact fun _ => hs.trans hz.symm
  · subst s
    rw [Function.update_self,Function.update_of_ne (hn z hz)]
    intro he
    exact False.elim (hi (Finset.mem_image.mpr ⟨z,hz,he.symm⟩))
  · subst z
    rw [Function.update_self,Function.update_of_ne (hn s hs)]
    intro he
    exact False.elim (hi (Finset.mem_image.mpr ⟨s,hs,he⟩))
  · rw [Function.update_of_ne (hn s hs),Function.update_of_ne (hn z hz)]
    exact hg hs hz

lemma erase_dummy (F : Family n m) (S : Finset (Fin m)) (t : Fin m)
    (ht : t ∉ S) (hs : S.card < n)
    (hf : ∀ g i, F (Function.update g t i) = F g)
    (H : TestPoly n m) (hh : ∀ g, Set.InjOn g ↑(insert t S) → F g = pull g H) :
    ∃ Q : TestPoly n m, ∀ g, Set.InjOn g ↑S → F g = pull g Q := by
  let K : TestPoly n m :=
    (∑ i : Fin n, replace t (.inl i) H) - ∑ s ∈ S, replace t (.inr s) H
  let a : ℂ := ((n - S.card : ℕ) : ℂ)
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hs).ne'
  refine ⟨C a⁻¹ * K,fun g hg => ?_⟩
  have hk : pull g K = C a * F g := by
    let Z (i : Fin n) := pull (Function.update g t i) H
    have hz (i : Fin n) (hi : i ∉ S.image g) : Z i = F g :=
      (hh _ (update_injective hg ht hi)).symm.trans (hf g i)
    simp only [K,map_sub,map_sum,pull_replace,Sum.elim_inl,Sum.elim_inr,id_eq]
    change (∑ i, Z i) - (∑ s ∈ S, Z (g s)) = _
    rw [← Finset.sum_image hg, ← Finset.sum_sdiff (Finset.subset_univ (S.image g)),
      add_sub_cancel_right]
    rw [Finset.sum_congr rfl (g := fun _ => F g)
      (fun i hi => hz i (Finset.mem_sdiff.mp hi).2),Finset.sum_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      Fintype.card_fin,Finset.card_image_of_injOn hg,nsmul_eq_mul]
    simp [a]
  have hC : pull g (C a⁻¹) = C a⁻¹ := rename_C _ _
  rw [map_mul,hC,hk,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]


lemma erase_subset (F : Family n n) (S : Finset (Fin n))
    (hf : ∀ t ∈ S, ∀ g i, F (Function.update g t i) = F g)
    (H : TestPoly n n) (hh : ∀ σ : Perm (Fin n), F σ = pull σ H) :
    ∃ Q : TestPoly n n, ∀ g, Set.InjOn g ↑Sᶜ → F g = pull g Q := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨H,fun g hg => ?_⟩
    have hi : Function.Injective g := by simpa using hg
    exact hh (Equiv.ofBijective g ⟨hi,Finite.surjective_of_injective hi⟩)
  | @insert t S ht ih =>
    obtain ⟨K,hk⟩ := ih fun s hs => hf s (Finset.mem_insert_of_mem hs)
    let B := (insert t S)ᶜ
    have hb : t ∉ B := by simp [B]
    have hl : B.card < n := by
      simpa using Finset.card_lt_univ_of_notMem hb
    have he : insert t B = Sᶜ := by
      ext i
      by_cases hi : i = t <;> simp [B,hi,ht]
    exact erase_dummy F B t hb hl (hf t (Finset.mem_insert_self ..)) K (by rw [he]; exact hk)

end IsoComm.Coloring.Partition
