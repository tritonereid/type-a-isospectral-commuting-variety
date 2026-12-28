import Proof.StairSlice
import Proof.StairParity
import Proof.StairRotate

/-!
# The polarized coefficient space
-/
noncomputable section
namespace IsoComm.Chart.Stair.ModulePath

open MvPolynomial Equiv
variable {n m d : ℕ} {P Q : PolyR n m} {a : Idx n m}

def Balanced (d : ℕ) (a : Idx n m) := ∀ i, degree a.2 i = d

def Space (d : ℕ) (P : PolyR n m) :=
  ∃ S F, (∀ z ∈ S, Balanced d z) ∧ P = poly S F

lemma Space.exact (h : Space d P) :
    ∃ S, (∀ z ∈ S, Balanced d z) ∧ P = poly S (fun z => slice z P) ∧
      ∀ z, z ∈ S ↔ slice z P ≠ 0 := by
  obtain ⟨S,F,hs,rfl⟩ := h
  refine ⟨S.filter (fun z => F z ≠ 0),fun _ hz => hs _ (Finset.mem_filter.mp hz).1, ?_, ?_⟩
  · unfold poly
    refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ S)
      (fun z hz h => ?_)).symm (Finset.sum_congr rfl ?_)
    · have he : F z = 0 := by simpa [hz] using h
      rw [he,map_zero,zero_mul]
    · intro z hz
      rw [← poly]
      simp only [slice_poly,(Finset.mem_filter.mp hz).1,↓reduceIte]
  · intro z
    rw [slice_poly,Finset.mem_filter]
    split <;> simp_all only [true_and,not_true_eq_false,false_and,ne_eq]

lemma Space.balanced (h : Space d P) (ha : slice a P ≠ 0) : Balanced d a := by
  obtain ⟨S,hs,_,he⟩ := h.exact
  exact hs a ((he a).mpr ha)

lemma Space.eq_zero (h : Space d P) (ha : ∀ z, slice z P = 0) : P = 0 := by
  obtain ⟨S,_,he,_⟩ := h.exact
  exact he.trans (by simp [poly,ha])

lemma Space.finite (h : Space d P) : {z | slice z P ≠ 0}.Finite := by
  obtain ⟨S,_,_,he⟩ := h.exact
  exact (Finset.finite_toSet S).subset fun z hz => (he z).mpr hz

lemma Space.zero (d : ℕ) : Space d (0 : PolyR n m) :=
  ⟨∅,0,by simp,by simp [poly]⟩

lemma Space.add (h : Space d P) (g : Space d Q) : Space d (P+Q) := by
  obtain ⟨S,F,hs,rfl⟩ := h
  obtain ⟨T,G,ht,rfl⟩ := g
  rw [← poly_extend (show S ⊆ S ∪ T from Finset.subset_union_left) F,
      ← poly_extend (show T ⊆ S ∪ T from Finset.subset_union_right) G]
  refine ⟨S ∪ T,fun z => (if z ∈ S then F z else 0) + (if z ∈ T then G z else 0),
    fun z hz => (Finset.mem_union.mp hz).elim (hs z) (ht z),?_⟩
  simp [poly,map_add,add_mul,Finset.sum_add_distrib]

lemma Space.mul (h : Space d P) (p : Y n) : Space d (P * rename yVar p) := by
  obtain ⟨S,F,hs,rfl⟩ := h
  exact ⟨S,fun z => F z * p,hs,(poly_scale S F p).symm⟩

lemma Space.slice_mul (h : Space d P) (p : Y n) (z : Idx n m) :
    slice z (P * rename yVar p) = slice z P * p := by
  obtain ⟨S,F,_,rfl⟩ := h
  rw [← poly_scale, slice_poly, slice_poly]
  split <;> simp

lemma Space.scale (h : Space d P) (c : ℂ) : Space d (C c * P) := by
  simpa [mul_comm] using h.mul (C c)

lemma Space.sub (h : Space d P) (g : Space d Q) : Space d (P-Q) := by
  simpa [sub_eq_add_neg] using h.add (g.scale (-1))

lemma Space.sum {ι : Type*} {s : Finset ι} {f : ι → PolyR n m}
    (h : ∀ i ∈ s, Space d (f i)) : Space d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact .zero d
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma Balanced.move (h : Balanced d a) (τ : Perm (Fin n)) :
    Balanced d (moveIdx τ a) := by
  intro i
  rw [← h (τ.symm i)]
  simp only [degree,moveIdx,Function.comp_apply,Equiv.eq_symm_apply]
  congr 1

lemma Space.perm (h : Space d P) (τ : Perm (Fin n)) : Space d (permuteCols τ P) := by
  obtain ⟨S,F,hs,rfl⟩ := h
  refine ⟨S.image (moveIdx τ), fun z => rename τ (F (moveIdx τ.symm z)), ?_, ?_⟩
  · intro z hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    exact (hs b hb).move τ
  rw [poly,map_sum,poly,Finset.sum_image (moveIdx_inj τ).injOn]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_mul,permute_y,permute_mon,moveIdx_inv]
  rfl

lemma Space.slice_move (h : Space d P) (τ : Perm (Fin n)) (z : Idx n m) :
    slice (moveIdx τ z) (permuteCols τ P) = rename τ (slice z P) := by
  obtain ⟨S,F,_,rfl⟩ := h
  exact slice_permute τ S F z

def Along (i j : Fin n) (d : ℕ) (P : PolyR n m) : Prop :=
  Order i j d P ∧
  (∀ g x y c u v, Polynomial.X ^ d ∣ pairPolynomial i j g x y c u v P) ∧
   ∀ g x y c u v, Polynomial.X ^ d ∣ pairPolynomial j i g x y c u v P

def Leading (a : Idx n m) (P : PolyR n m) : Prop :=
  ∀ z, slice z P ≠ 0 → z ≠ a → Lower z a

open scoped Classical in
def localFactor (E : Fin n → Fin n → Prop) (a : Idx n m) : Y n :=
  ∏ i, ∏ j ∈ Finset.univ.filter (i < ·),
    (X i - X j) ^ (if E i j then cost a.1 a.2 i j else 0)

def LocalSharp (E : Fin n → Fin n → Prop) (d : ℕ) (a : Idx n m) : Prop :=
  ∃ P, Space d P ∧ Leading a P ∧ slice a P = localFactor E a ∧
    ∀ i j, i < j → E i j → Along i j d P

def Sharp (d : ℕ) (a : Idx n m) : Prop :=
  ∃ P, Space d P ∧ Leading a P ∧ slice a P = factor (blockers a.1 a.2) a.2 ∧ PairDivisible d P

end IsoComm.Chart.Stair.ModulePath
