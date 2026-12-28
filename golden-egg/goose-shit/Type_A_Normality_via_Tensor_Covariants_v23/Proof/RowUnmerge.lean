import Proof.RowRelative

/-!
# Local inverse substitutions except at the chosen origin

For a separated set of labels, use the polynomial inverse on all other
columns. On the selected labels choose one of the two coordinates. A
degree-one lift follows whenever the polynomial already contains that
factor at the distinguished matrix entry.
-/

noncomputable section
namespace IsoComm.Chart.Row

open MvPolynomial

variable {n r : ℕ} {P : PolyR n r} {S : Finset (Fin n)}

def pick (t : Fin r) (b : Bool) := if b then Fin.last r else t.castSucc
def axis (j : Fin n) (b : Bool) : Fin n ⊕ Fin n := if b then .inl j else .inr j
def coordinate (j : Fin n) (b : Bool) : PolyR n r := X (.inr (axis j b))

lemma merge_pick (t : Fin r) (b : Bool) (j : Fin n) :
    merge t (v (pick t b) j) = v t j * coordinate j b := by
  cases b <;> simp [pick,coordinate,axis,x,y]

def adjust (S : Finset (Fin n)) (t : Fin r) (b : Bool) : Rows n r r :=
  fun i j => if i = t ∧ j ∈ S then coordinate j b * v i j else v i j

lemma adjust_empty (t : Fin r) (b : Bool) (P : PolyR n r) :
    subst (adjust ∅ t b) P = P := by
  have he : subst (adjust (n := n) ∅ t b) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩|z)
    · change subst (adjust ∅ t b) (v i j) = v i j
      simp [adjust]
    · exact subst_eig _ _
  exact DFunLike.congr_fun he P

lemma adjust_singleton (k : Fin n) (t : Fin r) (b : Bool) (P : PolyR n r) :
    subst (adjust {k} t b) P = scaleEntry k t (coordinate k b) P := by
  have he : subst (adjust {k} t b) = scaleEntry k t (coordinate k b) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩|z)
    · rw [scaleEntry_X]
      change subst (adjust {k} t b) (v i j) = _
      rw [subst_v]
      by_cases h : j = k <;> simp [adjust,entry,h,v]
    · rw [subst_eig,scaleEntry_X];simp [entry]
  exact DFunLike.congr_fun he P

namespace Contraction

variable (H : Contraction n)

def openRows (t : Fin r) (b : Bool) : Rows n r (r+1) :=
  fun i j => if i = t then
    includeCoeff _ (H.U j) * (v (Fin.last r) j + includeCoeff _ H.c * v t.castSucc j) +
      includeCoeff _ (H.M 1 j) * v (pick t b) j
    else includeCoeff _ H.D * v i.castSucc j

lemma openRows_decorated (t : Fin r) (b : Bool) (i : Fin r) : Decorated (H.openRows t b i) := by
  unfold openRows
  by_cases h : i = t
  · subst i
    simp only [↓reduceIte]
    exact (H.good ((Decorated.row (Fin.last r)).add
      ((Decorated.row t.castSucc).coeff H.c))).add
      ((H.mult_M 1) (Decorated.row (pick t b)))
  · simp only [h,↓reduceIte]
    exact (Decorated.row i.castSucc).coeff _

lemma merge_openRows (h : H.Selects S) (t : Fin r) (b : Bool) (i : Fin r) (j : Fin n) :
    merge t (H.openRows t b i j) = includeCoeff _ H.D * adjust S t b i j := by
  by_cases hi : i = t
  · subst i
    rw [openRows,ite_eq_left rfl,map_add,map_mul,map_add,map_mul,map_mul,
      merge_coeff,merge_coeff,merge_coeff,merge_v_last,merge_v_cast,merge_pick,ite_eq_left rfl]
    by_cases hj : j ∈ S
    · simp only [adjust, hj, and_self, ↓reduceIte, M, L, h.zero _ hj, map_zero, zero_mul, mul_zero, zero_add, sub_zero]
      ring
    · have he : includeCoeff r H.D = (x j + includeCoeff r H.c * y j) * includeCoeff r (H.U j) := by
        have hh := h.kill _ hj
        rw [M,map_one,one_mul,sub_eq_zero] at hh
        rw [hh,L,line,map_mul,map_add,map_mul,include_first,include_second]
      rw [h.kill _ hj,map_zero,zero_mul,add_zero,he]
      simp only [adjust,hj,and_false,ite_false]
      ring
  · simp [openRows,adjust,hi]

lemma merge_open (h : H.Selects S) (t : Fin r) (b : Bool) (P : PolyR n r) :
    merge t (subst (H.openRows t b) P) =
      subst (adjust S t b) (subst (dilate H.D) P) := by
  rw [merge_eq]
  apply subst_swap
  intro i j
  rw [← merge_eq, H.merge_openRows h,dilate,map_mul,subst_coeff,subst_v]

lemma local_adjusted (h : H.Separates S) (hI : Interpolation n r 1) (hS : S.card ≤ 1)
    (t : Fin r) (b : Bool) (hp : Relative S P) :
    H.D ^ (n+1) • subst (adjust S t b) P ∈ LinearMap.range (mergeMap n 1 t) := by
  have hgen := hp.clear_denom hI h hS
  let Q := subst (H.openRows t b) (H.D • P)
  have hQ : Generated 1 Q := decorated_generated _ (H.openRows_decorated t b) hgen
  refine ⟨⟨Q,hQ,fun i => i.elim0,fun i => i.elim0⟩,?_⟩
  change merge t Q = _
  unfold Q
  rw [H.merge_open h.toSelects,dilate_generated _ hgen,Nat.mul_one,
    ← map_pow,← smul_eq,subst_smul,subst_smul,smul_smul,pow_succ]

end Contraction
end IsoComm.Chart.Row
