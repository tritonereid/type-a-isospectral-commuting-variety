import Proof.StairTurn
import Proof.Antisym

/-!
# Lifting triangular realizations by rotation

The transformed polynomial is obtained by permuting the columns, multiplying
by the first x-variable and correcting the sign on the diagonal term.
-/

noncomputable section

namespace IsoComm.Chart.Stair

open MvPolynomial
variable {n m d : ℕ}

namespace Affine

lemma mon_rotate (c : Fin m → Fin (n+1)) (x : Fin (n+1) → ℕ) :
    mon (steps c) (levels x) = permuteCols (cycle n) (mon c x) * X (xVar 0) := by
  rw [mon,mon,← Equiv.prod_comp (cycle n) (fun i =>
    (X (xVar i) : PolyR (n+1) m) ^ levels x i)]
  simp only [levels_cycle,pow_add,Finset.prod_mul_distrib,map_mul,map_prod,map_pow,permuteCols_X]
  have he : (∏ i : Fin (n+1), (X (xVar (cycle n i)) : PolyR (n+1) m) ^
      (if i = Fin.last n then 1 else 0 : ℕ)) = X (xVar 0) := by
    rw [Finset.prod_eq_single (Fin.last n)]
    · simp only [ite_true,pow_one,cycle_last]
    · intro i _ hi; rw [ite_eq_right hi,pow_zero]
    · simp
  rw [he,mul_assoc]
  rfl

lemma y_rotate (p : MvPolynomial (Fin (n+1)) ℂ) :
    permuteCols (r := m) (cycle n) (rename yVar p) = rename yVar (rename (cycle n) p) := by
  rw [permuteCols,rename_rename,rename_rename]
  rfl

def coeffs (k : ℂ) (F : Idx (n+1) m → MvPolynomial (Fin (n+1)) ℂ) :=
  Function.extend rotate (fun z => C k * rename (cycle n) (F z)) 0

lemma coeffs_rotate (k : ℂ) (F : Idx (n+1) m → MvPolynomial (Fin (n+1)) ℂ)
    (z : Idx (n+1) m) : coeffs k F (rotate z) = C k * rename (cycle n) (F z) :=
  rotate_inj.extend_apply _ _ _

lemma poly_rotate (k : ℂ) (S : Finset (Idx (n+1) m))
    (F : Idx (n+1) m → MvPolynomial (Fin (n+1)) ℂ) :
    poly (S.image rotate) (coeffs k F) =
      k • (permuteCols (cycle n) (poly S F) * X (xVar 0)) := by
  rw [poly,poly,Finset.sum_image rotate_inj.injOn,map_sum,Finset.sum_mul,
    Algebra.smul_def,algebraMap_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [coeffs_rotate,map_mul,rename_C,map_mul,y_rotate]
  change _ * mon (steps z.2) (levels z.1) = _
  rw [mon_rotate]
  simp only [mul_assoc]

end Affine

open IsoComm.Chart.Stair.Affine

theorem Realize.rotate {a : Idx (n+1) m} (h : Realize d a) : Realize d (Affine.rotate a) := by
  obtain ⟨S,F,ha,hdeg,hlt,hF,hgen⟩ := h
  refine ⟨S.image Affine.rotate,coeffs (turnSign a.1 a.2) F,Finset.mem_image_of_mem _ ha,
    ?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    exact degree_steps (hdeg b hb)
  · intro z hz hne
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    exact lower_rotate (hlt b hb (fun e => hne (congrArg Affine.rotate e)))
  · rw [coeffs_rotate,hF,← factor_rotate _ (hdeg a ha)]
    rfl
  · rw [poly_rotate]
    exact ((hgen.permuteCols _).x 0).smul _


lemma Affine.exists_pred {a : Idx (n+1) m} (hx : 0 < a.1 0)
    (hc : ∀ i, degree a.2 i = d) :
    ∃ b : Idx (n+1) m, Affine.rotate b = a ∧ (∑ i, b.1 i) < (∑ i, a.1 i) ∧
      ∀ i, degree b.2 i = d := by
  let y (i : Fin (n+1)) := a.1 (cycle n i) - if i = Fin.last n then 1 else 0
  let g := (cycle n).symm ∘ a.2
  have hy : levels y = a.1 := by
    funext i
    cases i using Fin.cases with
    | zero =>
      rw [levels_zero]
      simp only [y,cycle_last,↓reduceIte]
      omega
    | succ j =>
      rw [levels_succ]
      simp only [y,cycle_cast,Fin.castSucc_ne_last,↓reduceIte,Nat.sub_zero]
  have hg : steps g = a.2 := by
    funext t
    exact (cycle n).apply_symm_apply _
  refine ⟨(y,g),Prod.ext hy hg,?_,?_⟩
  · have hs := levels_sum y
    rw [hy] at hs
    change ∑ i, y i < ∑ i, a.1 i
    omega
  intro i
  change degree g i = d
  rw [← degree_cycle g i,hg,hc]

theorem realize_of_first_pos {a : Idx (n+1) m} (hx : 0 < a.1 0)
    (hc : ∀ i, degree a.2 i = d)
    (ih : ∀ b : Idx (n+1) m, (∑ i, b.1 i) < (∑ i, a.1 i) →
      (∀ i, degree b.2 i = d) → Realize d b) : Realize d a := by
  obtain ⟨b,rfl,hlt,hdeg⟩ := Affine.exists_pred hx hc
  exact (ih b hlt hdeg).rotate

theorem realize_of_first_zero
    (hz : ∀ a : Idx (n+1) m, a.1 0 = 0 → (∀ i, degree a.2 i = d) → Realize d a)
    (a : Idx (n+1) m) (hc : ∀ i, degree a.2 i = d) : Realize d a := by
  induction a using (measure fun b : Idx (n+1) m => ∑ i, b.1 i).wf.induction with
  | h a ih =>
    by_cases he : a.1 0 = 0
    · exact hz a he hc
    exact realize_of_first_pos (Nat.pos_of_ne_zero he) hc (fun b hb => ih b hb)

end IsoComm.Chart.Stair
