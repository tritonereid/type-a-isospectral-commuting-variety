import Proof.V19CovSmoothNoether
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Selecting independent coordinate differentials at a prime
-/

noncomputable section
namespace IsoComm.V19.Hilb.Smooth
open Module LinearMap
open scoped Classical
variable {k B L : Type*} [Field k] [CommRing B] [Algebra k B]
variable [Field L] [Algebra k L] [Algebra B L] [IsScalarTower k B L]

def test (k L : Type*) [Field k] [Field L] [Algebra k B] [Algebra k L] [Algebra B L]
    [IsScalarTower k B L] (x : B) : Derivation k B L →ₗ[L] L where
  toFun D := D x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem select (k L : Type*) [Field k] [Field L] [Algebra k B] [Algebra k L] [Algebra B L]
    [IsScalarTower k B L] [Module.Finite L (Derivation k B L)] (s : Set B)
    (h : ∀ D : Derivation k B L, (∀ x ∈ s, D x = 0) → D = 0) :
    ∃ t : ℕ, ∃ x : Fin t → B, t ≤ finrank L (Derivation k B L) ∧ Function.Injective x ∧
      (∀ i, x i ∈ s) ∧ ∀ D : Derivation k B L, (∀ i, D (x i) = 0) → D = 0 := by
  obtain ⟨b,hb,hs,hi⟩ := exists_linearIndependent L (test k L '' s)
  have := hi.finite
  let := Fintype.ofFinite b
  let e := (Fintype.equivFin b).symm
  choose x hx he using fun i => hb (e i).property
  refine ⟨_,x,?_,?_,hx,?_⟩
  · simpa only [Module.finrank_linearMap_self] using hi.fintype_card_le_finrank
  · intro i j hij
    exact e.injective (Subtype.ext ((he i).symm.trans ((congrArg (test k L) hij).trans (he j))))
  intro D hD
  apply h
  intro u hu
  have ha : test k L u ∈ Submodule.span L b := by rw [hs]; exact Submodule.subset_span ⟨u,hu,rfl⟩
  change test k L u D = 0
  generalize test k L u = y at ha ⊢
  induction ha using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i,hi⟩ := e.surjective ⟨f,hf⟩
    have h' : test k L (x i) = f := (he i).trans (congrArg Subtype.val hi)
    rw [← h']
    exact hD i
  | zero => rfl
  | add f g _ _ hf hg => rw [LinearMap.add_apply,hf,hg,add_zero]
  | smul c f _ hf => rw [LinearMap.smul_apply,hf,smul_zero]

lemma indices {s t r : ℕ} (p : Ideal B) (x : Fin t → B) (hx : Function.Injective x)
    (z : Fin s → B) (h : ∀ i, x i ∈ (p : Set B) ∪ Set.range z) (ht : s+r < t) :
    ∃ f : Fin (r+1) → Fin t, Function.Injective f ∧ ∀ i, x (f i) ∈ p := by
  choose g hg using fun i : {i // x i ∉ p} => (h i.val).resolve_left i.property
  have hg' : Function.Injective g := by
    intro i j he
    exact Subtype.ext (hx ((hg i).symm.trans ((congrArg z he).trans (hg j))))
  have hle := Fintype.card_le_of_injective g hg'
  rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_fin] at hle
  have hl : r+1 ≤ Fintype.card {i // x i ∈ p} := by omega
  let e := (Fintype.equivFin {i // x i ∈ p}).symm
  refine ⟨fun i => (e (Fin.castLE hl i)).val,?_,fun i => (e _).property⟩
  exact Subtype.val_injective.comp (e.injective.comp (Fin.castLE_injective hl))

theorem local_tests (k : Type*) [Field k] [CharZero k] [Algebra k B] [Algebra.FiniteType k B]
    (p : Ideal B) [p.IsPrime] [Module.Finite p.ResidueField (Derivation k B p.ResidueField)]
    (d r : ℕ) (h₁ : ringKrullDim (B ⧸ p) + r < (d : WithBot ℕ∞))
    (h₂ : finrank p.ResidueField (Derivation k B p.ResidueField) ≤ d) :
    ∃ t : ℕ, ∃ x : Fin t → B, t ≤ d ∧
      (∀ D : Derivation k B p.ResidueField, (∀ i, D (x i) = 0) → D = 0) ∧
      (d ≤ t → ∃ f : Fin (r+1) → Fin t, Function.Injective f ∧ ∀ i, x (f i) ∈ p) := by
  obtain ⟨s,z,hs,hz⟩ := noether_params k p
  rw [hs,← Nat.cast_add] at h₁
  have h : s + r < d := by exact_mod_cast h₁
  obtain ⟨t,x,ht,hi,hx,he⟩ := select k p.ResidueField ((p : Set B) ∪ Set.range z)
    (fun D h => hz D (fun i => h _ (Or.inr (Set.mem_range_self i))) (fun x hx => h _ (Or.inl hx)))
  exact ⟨t,x,ht.trans h₂,he,fun hd => indices p x hi z hx (lt_of_lt_of_le h hd)⟩

end IsoComm.V19.Hilb.Smooth
