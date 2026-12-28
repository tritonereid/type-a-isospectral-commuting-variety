import Proof.WordRegular
import Proof.BasedPerm
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# From products of coordinate differences to the alternating projection

For multilinear polynomials, the signed sum over permutations sends each
monomial to a scalar multiple of one decorated determinant. Hence it suffices
to produce the invariant part for a single transposition, uniformly in the
polynomial being tested.
-/

noncomputable section
open MvPolynomial Equiv Matrix
namespace IsoComm.Chart

variable {n r d : ℕ} {P : PolyR n r}

theorem permuteCols_one (P : PolyR n r) : permuteCols (1 : Perm (Fin n)) P = P := by
  have h : permuteCols (r := r) (1 : Perm (Fin n)) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    rintro (⟨a,j⟩|i|i) <;> simp [permuteColsVar]
  rw [h]; rfl

theorem permuteCols_mul (σ τ : Perm (Fin n)) (P : PolyR n r) :
    permuteCols (σ * τ) P = permuteCols σ (permuteCols τ P) := by
  have h : permuteCols (r := r) (σ * τ) = (permuteCols σ).comp (permuteCols τ) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨a,j⟩|i|i) <;> simp [permuteColsVar]
  exact DFunLike.congr_fun h P

theorem Generated.permuteCols (σ : Perm (Fin n)) (h : Generated d P) :
    Generated d (Chart.permuteCols σ P) := by
  induction h with
  | zero => rw [_root_.map_zero]; exact .zero _
  | const z => rw [Chart.permuteCols,rename_C]; exact .const _
  | add _ _ hp hq => rw [map_add]; exact hp.add hq
  | x i _ hp => rw [map_mul,permuteCols_X]; exact hp.x (σ i)
  | y i _ hp => rw [map_mul,permuteCols_X]; exact hp.y (σ i)
  | det rows a b _ hp =>
    rw [map_mul,permuteCols_det,mul_left_comm]
    have hh := (hp.det rows a b).smul ((σ.sign : ℤ) : ℂ)
    simpa [Algebra.smul_def] using hh

namespace Signs

structure Good (P : PolyR n r) : Prop where
  weight : IsWeightedHomogeneous (columnWeight n r) P (fun _ => 1)
  pair : PairDivisible 1 P

lemma Good.add {Q : PolyR n r} (h : Good P) (k : Good Q) : Good (P+Q) := by
  refine ⟨h.weight.add k.weight,?_⟩
  intro i j hij g a b c u v
  rw [pairPolynomial,map_add]
  exact dvd_add (h.pair i j hij g a b c u v) (k.pair i j hij g a b c u v)

lemma permute_weight (σ : Perm (Fin n))
    (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => d)) :
    IsWeightedHomogeneous (columnWeight n r) (permuteCols σ P) (fun _ => d) := by
  apply weight_of_colRescale
  intro j
  have he : (aeval (colRescale j 2)).comp (permuteCols (r := r) σ) =
      (permuteCols σ).comp (aeval (colRescale (σ.symm j) 2)) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨a,k⟩|k|k) <;>
      simp [colRescale,columnWeight,permuteColsVar,Pi.single_apply,permuteCols,σ.symm_apply_eq]
  have hh := DFunLike.congr_fun he P
  rw [AlgHom.comp_apply,AlgHom.comp_apply,colRescale_of_weight hw,map_mul,permuteCols,
    rename_C] at hh
  exact hh

lemma Good.perm (h : Good P) (σ : Perm (Fin n)) : Good (permuteCols σ P) := by
  have hw := permute_weight σ h.weight
  refine ⟨hw,(Word.pair_iff_collapse hw).mpr ?_⟩
  intro i j hij
  have he : (rename (Word.collapse i j)).comp (permuteCols (r := r) σ) =
      (permuteCols σ).comp (rename (Word.collapse (σ.symm i) (σ.symm j))) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨a,k⟩|k|k) <;> by_cases hk : σ k = j <;>
      simp [permuteColsVar,Word.collapse,CRT.merge,gVar,xVar,yVar,σ.eq_symm_apply,hk]
  rw [← AlgHom.comp_apply,he,AlgHom.comp_apply,
    (Word.pair_iff_collapse h.weight).mp h.pair _ _ (σ.symm.injective.ne hij),map_zero]

def simple (rows : Fin n → Fin r) (a b : Fin n → ℕ) : PolyR n r :=
  ∏ i, X (.inl (rows i,i)) * X (.inr (.inl i)) ^ a i * X (.inr (.inr i)) ^ b i

lemma monomial_simple {m : VarsR n r →₀ ℕ}
    (hw : Finsupp.weight (columnWeight n r) m = fun _ => 1) (z : ℂ) :
    ∃ (rows : Fin n → Fin r) (a b : Fin n → ℕ), monomial m z = C z * simple rows a b := by
  have hh (i : Fin n) : ∑ j, m (.inl (j,i)) = 1 := by
    rw [← weight_apply,hw]
  choose rows hr using fun i => Row.choose_one (hh i)
  refine ⟨rows,fun i => m (.inr (.inl i)),fun i => m (.inr (.inr i)),?_⟩
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun s => pow_zero _),
    Fintype.prod_sum_type,Fintype.prod_prod_type,Finset.prod_comm,Fintype.prod_sum_type,simple]
  simp [hr,Finset.prod_mul_distrib,mul_assoc]

def signed (σ : Perm (Fin n)) (P : PolyR n r) :=
  (↑(σ.sign : ℤ) : PolyR n r) * permuteCols σ⁻¹ P

def alt (P : PolyR n r) := ∑ σ : Perm (Fin n), signed σ P

lemma alt_simple (rows : Fin n → Fin r) (a b : Fin n → ℕ) :
    alt (simple rows a b) = detTerm rows a b := by
  rw [alt,detTerm,Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [signed,simple,map_prod,← Equiv.prod_comp σ]
  simp [permuteColsVar]

theorem alt_generated (h : IsWeightedHomogeneous (columnWeight n r) P (fun _ => 1)) :
    Generated 1 (alt P) := by
  unfold alt signed
  rw [P.as_sum]
  simp only [map_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Generated.sum
  intro m hm
  obtain ⟨rows,a,b,he⟩ := monomial_simple (h (MvPolynomial.mem_support_iff.mp hm)) (P.coeff m)
  simp only [he,map_mul,permuteCols,rename_C]
  have hh := (Generated.term rows a b).smul (P.coeff m)
  rw [Algebra.smul_def,← alt_simple,alt,Finset.mul_sum] at hh
  convert hh using 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [signed,permuteCols,algebraMap_eq,mul_left_comm]

lemma signed_swap (σ : Perm (Fin n)) (i j : Fin n) (hij : i ≠ j) (P : PolyR n r) :
    signed (swap i j * σ) P = -signed σ (permuteCols (swap i j) P) := by
  rw [signed,signed,_root_.mul_inv_rev,permuteCols_mul,Perm.sign_mul,Perm.sign_swap hij]
  simp

theorem generated_signed_sub (hs : ∀ i j : Fin n, i ≠ j →
    Generated 1 (P + permuteCols (swap i j) P)) (σ : Perm (Fin n)) :
    Generated 1 (P - signed σ P) := by
  induction σ using Perm.swap_induction_on with
  | one => simpa [signed,permuteCols_one] using (Generated.zero (n := n) (r := r) 1)
  | swap_mul σ i j hij ih =>
    have hs' := ((hs i j hij).permuteCols σ⁻¹).smul ((σ.sign : ℤ) : ℂ)
    have he : Generated 1 (signed σ P + signed σ (permuteCols (swap i j) P)) := by
      simpa [Algebra.smul_def,signed,mul_add] using hs'
    rw [signed_swap σ i j hij]
    convert ih.add he using 1
    abel

theorem generated_of_transpositions (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => 1))
    (hs : ∀ i j : Fin n, i ≠ j → Generated 1 (P + permuteCols (swap i j) P)) :
    Generated 1 P := by
  have h := (Generated.sum (s := Finset.univ) (fun σ _ => generated_signed_sub hs σ)).add
    (alt_generated hw)
  rw [Finset.sum_sub_distrib,alt,sub_add_cancel,Finset.sum_const,Finset.card_univ] at h
  let t := (Fintype.card (Perm (Fin n)) : ℂ)
  have ht : t ≠ 0 := by unfold t; exact_mod_cast (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  have hh : Generated 1 (t • P) := by simpa only [t,Nat.cast_smul_eq_nsmul] using h
  simpa only [inv_smul_smul₀ ht] using hh.smul t⁻¹

lemma move_pair {a b i j : Fin n} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ : Perm (Fin n), σ a = i ∧ σ b = j := by
  let τ := swap a i
  have ha : τ a = i := swap_apply_left _ _
  have hb : i ≠ τ b := ha ▸ τ.injective.ne hab
  exact ⟨swap (τ b) j * τ,by rw [Perm.mul_apply,ha,swap_apply_of_ne_of_ne hb hij],
    swap_apply_left _ _⟩

lemma perm_swap (σ : Perm (Fin n)) (a b : Fin n) (P : PolyR n r) :
    permuteCols σ (permuteCols (swap a b) P) =
      permuteCols (swap (σ a) (σ b)) (permuteCols σ P) := by
  rw [← permuteCols_mul,← permuteCols_mul]
  have he : σ * swap a b = swap (σ a) (σ b) * σ :=
    Perm.ext fun k => σ.injective.map_swap _ _ _
  rw [he]

theorem generated_of_symmetric_add {a b : Fin n} (hab : a ≠ b)
    (h : ∀ σ : Perm (Fin n), Generated 1
      (permuteCols σ P + permuteCols (swap a b) (permuteCols σ P)))
    (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => 1)) :
    Generated 1 P := by
  apply generated_of_transpositions hw
  intro i j hij
  obtain ⟨σ,ha,hb⟩ := move_pair hab hij
  have hh := (h σ⁻¹).permuteCols σ
  rw [map_add,perm_swap,← permuteCols_mul,mul_inv_cancel,permuteCols_one,ha,hb] at hh
  exact hh

end Signs
end IsoComm.Chart
