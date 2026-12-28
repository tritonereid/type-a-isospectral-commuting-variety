import Proof.V19CxBockPi

/-!
# Gluing modulo diagonal differences on singleton charts
-/

noncomputable section
namespace IsoComm.V19.Bock
open RingTheory.Sequence
open scoped Classical

variable {R : Type} [CommRing R]

open Cx Cech Compress

variable {t : ℕ} {M : Type} [AddCommGroup M] [Module R M] (X : Cover R M t)
  (K : Type) [Field K] [Algebra R K] [Module K M] [IsScalarTower R K M]

variable (L : List R)

def Matches (f : Fin t → M) : Prop :=
  (∀ i, f i ∈ X.sec {i}) ∧ ∀ i j, f j - f i ∈ Ideal.ofList L • X.sec {i,j}

def ComesFrom (f : Fin t → M) : Prop :=
  ∃ g : globs X, ∀ i, f i - g.val ∈ Ideal.ofList L • X.sec {i}

def tuple (x : X.cube.Term 1) : Fin t → M := fun i => row X x {i}

lemma tuple_smul (r : R) (x : X.cube.Term 1) : tuple X (r • x) = r • tuple X x := by
  funext i
  unfold tuple
  rw [row_smul]
  rfl

lemma tuple_exists {f : Fin t → M} (hf : ∀ i, f i ∈ X.sec {i}) :
    ∃ x, tuple X x = f := by
  choose i hi using fun E : Cell t 1 => Finset.card_eq_one.mp E.property
  have h (E : Cell t 1) : f (i E) ∈ X.part E.val := by
    rw [X.part_eq (Finset.card_pos.mp (E.property.symm ▸ (show 0 < 1 by decide)))]
    exact (congrArg (X.sec) (hi E)).symm ▸ hf _
  refine ⟨fun E => ⟨_,h E⟩,?_⟩
  funext j
  unfold tuple
  erw [row_apply X _ (Finset.card_singleton j)]
  exact congrArg f (Finset.singleton_inj.mp (hi ⟨{j},Finset.card_singleton j⟩).symm)

lemma matches_iff (x : X.cube.Term 1) :
    (augment X K).Cycle L 0 x ↔ Matches X L (tuple X x) := by
  change X.cube.d 1 x ∈ red L (X.cube.Term 2) ↔ _
  rw [red_term X L (by decide : 0 < 2),row_d X K]
  constructor
  · intro h
    refine ⟨fun i => row_mem X _ _,?_⟩
    have hh (i j : Fin t) (hij : i < j) :
        tuple X x j - tuple X x i ∈ Ideal.ofList L • X.sec {i,j} := by
      have := h {i,j} (Finset.card_pair hij.ne)
      rwa [pair_formula K _ hij] at this
    intro i j
    rcases lt_trichotomy i j with e|rfl|e
    · exact hh i j e
    · rw [sub_self]
      exact zero_mem _
    · rw [Finset.pair_comm,sub_mem_comm_iff]
      exact hh j i e
  · intro h S hS
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hS
    rcases lt_or_gt_of_ne hij with e|e
    · rw [pair_formula K _ e]
      exact h.2 i j
    · rw [Finset.pair_comm,pair_formula K _ e]
      exact h.2 j i

lemma comesFrom_iff (x : X.cube.Term 1) :
    (augment X K).Bound L 0 x ↔ ComesFrom X L (tuple X x) := by
  change (∃ y, x - place X y ∈ red L (X.cube.Term 1)) ↔ _
  unfold ComesFrom
  apply exists_congr
  intro y
  rw [red_term X L (by decide : 0 < 1)]
  constructor
  · intro h i
    have ht := h {i} (Finset.card_singleton i)
    rw [row_apply X _ (Finset.card_singleton i)] at ht
    rw [tuple,row_apply X _ (Finset.card_singleton i)]
    exact ht
  · intro h S hS
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hS
    have ht := h i
    rw [tuple,row_apply X _ (Finset.card_singleton i)] at ht
    rw [row_apply X _ (Finset.card_singleton i)]
    exact ht


lemma glues (he : (augment X K).Exact L 0) {f : Fin t → M}
    (hf : Matches X L f) : ComesFrom X L f := by
  obtain ⟨x,rfl⟩ := tuple_exists X hf.1
  exact (comesFrom_iff X K L x).mp (he _ ((matches_iff X K L x).mpr hf))

variable {X L}

lemma Matches.map {N : Type} [AddCommGroup N] [Module R N]
    {Y : Cover R N t} (g : M →ₗ[R] N) (hg : ∀ S, ∀ x ∈ X.sec S, g x ∈ Y.sec S)
    {f : Fin t → M} (hf : Matches X L f) : Matches Y L (fun i => g (f i)) := by
  refine ⟨fun i => hg _ _ (hf.1 i),fun i j => ?_⟩
  rw [← map_sub]
  exact map_reduction g (hg _) (hf.2 i j)

lemma Matches.correct {f : Fin t → M} (hf : Matches X L f) (g : globs X) :
    Matches X L (fun i => f i - g.val) := by
  refine ⟨fun i => sub_mem (hf.1 i) (g.property _ (Finset.singleton_nonempty i)),?_⟩
  intro i j
  rw [sub_sub_sub_cancel_right]
  exact hf.2 i j

end IsoComm.V19.Bock

