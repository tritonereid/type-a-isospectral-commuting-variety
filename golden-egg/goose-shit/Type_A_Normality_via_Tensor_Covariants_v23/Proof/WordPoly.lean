import Proof.WordCompat
import Proof.RowDegree

/-!
# Words as multihomogeneous polynomials

The coefficient of a word remains a polynomial in the second coordinates.
Words with each exponent bounded by D give a basis for the corresponding
bounded piece of the multilinear polynomial space.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Chart.Word
variable {n r D : ℕ} {m p : Word n r D} {q : VarsR n r →₀ ℕ}

def exps (m : Word n r D) : VarsR n r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun
    | .inl (a,k) => if a = m.c k then 1 else 0
    | .inr (.inl k) => (m.x k).val
    | .inr (.inr _) => 0

@[simp] theorem exps_g (m : Word n r D) (a : Fin r) (k : Fin n) :
    m.exps (gVar a k) = if a = m.c k then 1 else 0 := rfl

@[simp] theorem exps_x (m : Word n r D) (k : Fin n) :
    m.exps (xVar k) = (m.x k).val := rfl

@[simp] theorem exps_y (m : Word n r D) (k : Fin n) : m.exps (yVar k) = 0 := rfl

theorem exps_injective : Function.Injective (exps (n := n) (r := r) (D := D)) := by
  intro m p h
  refine Word.ext (funext fun k => Fin.ext ?_) (funext fun k => ?_)
  · exact DFunLike.congr_fun h (xVar k)
  · have := DFunLike.congr_fun h (gVar (m.c k) k)
    simpa using this

theorem sub_y (P : CRT.Ring n) : Project.substPoly (yEmbedding n r) (rename yVar P) = C P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [rename_C,Project.substPoly,aeval_C,algebraMap_apply,algebraMap_eq]
  | add P Q h g => rw [map_add,map_add,h,g,map_add]
  | mul_X P i h =>
    rw [map_mul,map_mul,h,map_mul,rename_X,Project.substPoly,aeval_X]
    exact congrArg (HMul.hMul _) (Project.subst_in (yEmbedding n r) i)

theorem sub_mono (hq : ∀ k, q (yVar k) = 0) (P : CRT.Ring n) :
    Project.substPoly (yEmbedding n r) (rename yVar P * monomial q 1) = monomial q P := by
  have hx : Project.outside (yEmbedding n r) q = q := by
    ext s
    by_cases hs : s ∈ Set.range (yEmbedding n r)
    · obtain ⟨k,rfl⟩ := hs
      rw [Project.outside_in]
      exact (hq k).symm
    · exact Project.outside_out _ _ hs
  have hy : Project.inside (yEmbedding n r) q = 0 := by ext k; exact hq k
  rw [map_mul,sub_y,Project.subst_monomial,hx,hy,← C_apply,map_one,C_mul_monomial,mul_one]

def poly (F : Family n r D) : PolyR n r :=
  ∑ m, rename yVar (F m) * monomial m.exps 1

theorem sub_poly (F : Family n r D) :
    Project.substPoly (yEmbedding n r) (poly F) = ∑ m, monomial m.exps (F m) := by
  rw [poly,map_sum]
  exact Finset.sum_congr rfl fun m _ => sub_mono (exps_y m) _

theorem sub_inj : Function.Injective (Project.substPoly (yEmbedding n r)) := by
  intro P Q h
  apply MvPolynomial.ext
  intro e
  have he : yCoeff e P = yCoeff e Q := by unfold yCoeff Project.block; rw [h]
  rw [← withY_self e, ← coeff_yCoeff, ← coeff_yCoeff, he]

theorem outside_exps (m : Word n r D) :
    Project.outside (yEmbedding n r) m.exps = m.exps := by
  ext s
  by_cases hs : s ∈ Set.range (yEmbedding n r)
  · obtain ⟨k,rfl⟩ := hs
    rw [Project.outside_in]
    rfl
  exact Project.outside_out _ _ hs

theorem outside_apply (q : VarsR n r →₀ ℕ) {s : VarsR n r}
    (h : s ∉ Set.range (yEmbedding n r)) :
    Project.outside (yEmbedding n r) q s = q s := Project.outside_out _ _ h

theorem yCoeff_poly (F : Family n r D) (m : Word n r D) :
    yCoeff m.exps (poly F) = F m := by
  unfold yCoeff Project.block
  rw [sub_poly, outside_exps, coeff_sum]
  simp only [coeff_monomial, exps_injective.eq_iff,Fintype.sum_ite_eq]

theorem poly_inj : Function.Injective (poly (n := n) (r := r) (D := D)) := by
  intro F G h
  funext m
  rw [← yCoeff_poly F m,h,yCoeff_poly]

theorem poly_support (F : Family n r D) (hq : q ∈ (poly F).support) :
    ∃ m : Word n r D, q = withY m.exps (yExp q) := by
  have he : yCoeff q (poly F) ≠ 0 := by
    refine MvPolynomial.ne_zero_iff.mpr ⟨yExp q,?_⟩
    rw [coeff_yCoeff, withY_self]
    exact mem_support_iff.mp hq
  unfold yCoeff Project.block at he
  rw [sub_poly, coeff_sum] at he
  obtain ⟨m,_,hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [coeff_monomial] at hm
  split at hm
  · rename_i h
    refine ⟨m,Eq.symm ?_⟩
    rw [withY, Project.join_eq_iff, outside_exps]
    exact ⟨h.symm,rfl⟩
  contradiction

theorem poly_weight (F : Family n r D) :
    IsWeightedHomogeneous (columnWeight n r) (poly F) (fun _ => 1) := by
  intro q hq
  obtain ⟨m,he⟩ := poly_support F (mem_support_iff.mpr hq)
  funext i
  rw [Pivot.col_degree,he]
  simp only [gVar,withY_g]
  change (∑ a, m.exps (gVar a i)) = 1
  simp

theorem poly_bound (F : Family n r D) (q) (hq : q ∈ (poly F).support) (i : Fin n) :
    q (xVar i) ≤ D := by
  obtain ⟨m,he⟩ := poly_support F hq
  rw [he,xVar,withY_x]
  exact Nat.lt_succ_iff.mp (m.x i).isLt

theorem word_of_support {P : PolyR n r}
    (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => 1))
    (hD : ∀ m ∈ P.support, ∀ i, m (xVar i) ≤ D)
    (hq : q ∈ P.support) :
    ∃ m : Word n r D, q = withY m.exps (yExp q) := by
  have h (k : Fin n) : ∑ a, q (gVar a k) = 1 := by
    rw [← Pivot.col_degree,hw (mem_support_iff.mp hq)]
  choose c hc using fun k => Chart.Row.choose_one (h k)
  let m : Word n r D := ⟨fun i => ⟨q (xVar i),Nat.lt_succ_iff.mpr (hD q hq i)⟩, c⟩
  refine ⟨m,?_⟩
  ext (⟨a,k⟩|k|k)
  · rw [withY_g]
    exact hc k a
  · rw [withY_x]; rfl
  · rw [withY_y]; rfl

theorem poly_exists {P : PolyR n r}
    (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => 1))
    (hD : ∀ m ∈ P.support, ∀ i, m (xVar i) ≤ D) :
    ∃ F : Family n r D, poly F = P := by
  let F : Family n r D := fun m => yCoeff m.exps P
  refine ⟨F,?_⟩
  apply MvPolynomial.ext
  intro q
  have h (m : Word n r D) (he : q = withY m.exps (yExp q)) :
      (poly F).coeff q = P.coeff q := by
    rw [he, ← coeff_yCoeff, ← coeff_yCoeff, yCoeff_poly]
  by_cases hq : q ∈ P.support
  · obtain ⟨m,he⟩ := word_of_support hw hD hq
    exact h m he
  by_cases hq' : q ∈ (poly F).support
  · obtain ⟨m,he⟩ := poly_support F hq'
    exact h m he
  simp only [mem_support_iff, not_ne_iff] at hq hq'
  rw [hq,hq']

end IsoComm.Chart.Word
