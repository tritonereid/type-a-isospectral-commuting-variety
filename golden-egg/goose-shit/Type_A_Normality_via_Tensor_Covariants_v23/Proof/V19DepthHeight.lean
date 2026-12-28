import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Basic.Complex.Basic

/-!
# Codimension of a polynomial coordinate diagonal

The map f records the prescribed equalities. Eliminate the non-representative
variables one at a time. The intermediate kernels form a prime chain of exactly
the required length. For the reverse inequality, these same coordinate
differences generate the final kernel, so Krull's height theorem applies.
-/

noncomputable section
namespace IsoComm.V19.Diagonal
open MvPolynomial
variable {σ τ : Type*} {f : σ → τ}

def anchor (f : σ → τ) (i : σ) : σ :=
  Classical.choose (show ∃ j, f j = f i from ⟨i,rfl⟩)

lemma anchor_value (f : σ → τ) (i : σ) : f (anchor f i) = f i :=
  Classical.choose_spec (show ∃ j, f j = f i from ⟨i,rfl⟩)

lemma anchor_eq {i j : σ} (h : f i = f j) : anchor f i = anchor f j := by
  unfold anchor
  congr 1
  exact funext fun k => propext (by rw [h])

@[simp] lemma anchor_anchor (f : σ → τ) (i : σ) : anchor f (anchor f i) = anchor f i :=
  anchor_eq (anchor_value _ _)

variable [DecidableEq σ]

def chooseLabel (f : σ → τ) (S : Finset σ) (i : σ) :=
  if i ∈ S then anchor f i else i

def kernel (f : σ → τ) (S : Finset σ) : Ideal (MvPolynomial σ ℂ) :=
  RingHom.ker (rename (chooseLabel f S)).toRingHom

instance kernel_prime (f : σ → τ) (S : Finset σ) : (kernel f S).IsPrime :=
  RingHom.ker_isPrime _

lemma mem_kernel (S : Finset σ) (P : MvPolynomial σ ℂ) :
    P ∈ kernel f S ↔ rename (chooseLabel f S) P = 0 := Iff.rfl

@[simp] lemma label_anchor (f : σ → τ) (S : Finset σ) (i : σ) :
    chooseLabel f S (anchor f i) = anchor f i := by simp [chooseLabel]

lemma sub_mem_iff (S : Finset σ) (i j : σ) :
    X i - X j ∈ kernel f S ↔ chooseLabel f S i = chooseLabel f S j := by
  rw [mem_kernel,map_sub,rename_X,rename_X,sub_eq_zero,X_injective.eq_iff]

lemma coord_mem (S : Finset σ) (i : σ) (hi : i ∈ S) :
    X i - X (anchor f i) ∈ kernel f S := by
  rw [sub_mem_iff,label_anchor,chooseLabel,ite_eq_left hi]

theorem kernel_eq (f : σ → τ) (S : Finset σ) :
    kernel f S = Ideal.span ((fun i => X i - X (anchor f i)) '' (S : Set σ)) := by
  let I : Ideal (MvPolynomial σ ℂ) := Ideal.span ((fun i => X i - X (anchor f i)) '' (S : Set σ))
  apply le_antisymm
  · intro P hP
    rw [mem_kernel] at hP
    suffices h : P - rename (chooseLabel f S) P ∈ I by rwa [hP,sub_zero] at h
    clear hP
    induction P using MvPolynomial.induction_on with
    | C a => rw [rename_C,sub_self];exact I.zero_mem
    | add P Q h g => rw [map_add,add_sub_add_comm];exact I.add_mem h g
    | mul_X P i h =>
      rw [map_mul,rename_X]
      have hi : X i - X (chooseLabel f S i) ∈ I := by
        by_cases h : i ∈ S
        · rw [chooseLabel,ite_eq_left h]
          exact Ideal.subset_span (Set.mem_image_of_mem _ h)
        · rw [chooseLabel,ite_eq_right h,sub_self];exact I.zero_mem
      rw [← sub_add_sub_cancel (P * X i) (P * X (chooseLabel f S i)),
        ← mul_sub,← sub_mul]
      exact I.add_mem (I.mul_mem_left _ hi) (I.mul_mem_right _ h)
  apply Ideal.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact coord_mem S i hi

lemma kernel_mono {S T : Finset σ} (h : S ⊆ T) : kernel f S ≤ kernel f T := by
  rw [kernel_eq,kernel_eq]
  exact Ideal.span_mono (Set.image_mono h)

lemma height_lower (f : σ → τ) (S : Finset σ) (h : ∀ i ∈ S, anchor f i ≠ i) :
    (S.card : ℕ∞) ≤ (kernel f S).height := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hk : kernel f S < kernel f (insert i S) := by
      refine lt_of_le_not_ge (kernel_mono (Finset.subset_insert _ _)) ?_
      intro hg
      have hm := hg (coord_mem _ i (Finset.mem_insert_self i S))
      rw [sub_mem_iff,label_anchor,chooseLabel,ite_eq_right hi] at hm
      exact h i (Finset.mem_insert_self i S) hm.symm
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj))) _).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime hk)

variable [Fintype σ]

lemma height_upper (f : σ → τ) (S : Finset σ) : (kernel f S).height ≤ (S.card : ℕ∞) := by
  have h := (kernel_prime f S).ne_top
  rw [kernel_eq] at h ⊢
  refine (Ideal.height_span_le_ncard_of_span_ne_top (S.finite_toSet.image _) h).trans ?_
  rw [Nat.cast_le]
  exact (Set.ncard_image_le S.finite_toSet).trans (Set.ncard_coe_finset _).le

def dependent (f : σ → τ) := Finset.univ.filter fun i => anchor f i ≠ i

@[simp] lemma mem_dependent (i : σ) : i ∈ dependent f ↔ anchor f i ≠ i := by simp [dependent]

lemma card_dependent [DecidableEq τ] (f : σ → τ) :
    (dependent f).card = Fintype.card σ - (Finset.univ.image f).card := by
  have hi : Set.InjOn f (↑(dependent f)ᶜ : Set σ) := by
    intro a ha b hb e
    have ha' : anchor f a = a := by simpa using ha
    have hb' : anchor f b = b := by simpa using hb
    exact ha'.symm.trans ((anchor_eq e).trans hb')
  have he : (dependent f)ᶜ.image f = Finset.univ.image f := by
    apply Finset.Subset.antisymm (Finset.image_mono f (Finset.subset_univ _))
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨anchor f i,by simp,anchor_value f i⟩
  have hh := Finset.card_add_card_compl (dependent f)
  rw [← he,Finset.card_image_of_injOn hi]
  omega

def ideal (f : σ → τ) := kernel f (dependent f)

instance ideal_prime (f : σ → τ) : (ideal f).IsPrime := kernel_prime _ _

lemma ideal_eq (f : σ → τ) :
    ideal f = Ideal.span ((fun i => X i - X (anchor f i)) '' (dependent f : Set σ)) :=
  kernel_eq _ _

theorem ideal_height [DecidableEq τ] (f : σ → τ) :
    (ideal f).height = ↑(Fintype.card σ - (Finset.univ.image f).card) := by
  rw [← card_dependent]
  exact le_antisymm (height_upper _ _) (height_lower _ _ (fun _ h => (mem_dependent _).mp h))

lemma all_labels (f : σ → τ) (i : σ) : chooseLabel f (dependent f) i = anchor f i := by
  by_cases h : anchor f i = i <;> simp [chooseLabel,h]

theorem difference {i j : σ} : X i - X j ∈ ideal f ↔ f i = f j := by
  rw [ideal,sub_mem_iff,all_labels,all_labels]
  exact ⟨fun h => by simpa only [anchor_value] using congrArg f h,anchor_eq⟩

theorem ideal_le {I : Ideal (MvPolynomial σ ℂ)} :
    ideal f ≤ I ↔ ∀ i j, f i = f j → X i - X j ∈ I := by
  refine ⟨fun h _ _ he => h (difference.mpr he),fun h => ?_⟩
  rw [ideal_eq]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  exact h _ _ (anchor_value f i).symm

end IsoComm.V19.Diagonal
