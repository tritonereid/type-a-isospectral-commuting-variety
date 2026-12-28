import Proof.V19CovFiberLift
import Proof.V19DepthDen

/-!
# Polynomial vector fields on the ordered Hilbert chart

The plane vector field x^u y^v ∂/∂x differentiates a determinant into a
sum of determinants, with the exponents in exactly one column changed.
The alternant ideal contains every such determinant, so the quotient
rule preserves each affine chart intersection.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Fiber
open MvPolynomial Cx
open scoped nonZeroDivisors TensorProduct
variable {n m : ℕ} {S : Finset (Fin (count n m))}

lemma deriv_prod {F A ι : Type*} [CommRing F] [CommRing A] [Algebra F A] [DecidableEq ι]
    (D : Derivation F A A) (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, ∏ j ∈ s, Function.update f i (D (f i)) j := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,D.map_one_eq_zero,Finset.sum_empty]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,D.leibniz,ih,smul_eq_mul,smul_eq_mul,Finset.mul_sum,
      Finset.sum_insert hi,add_comm,Finset.prod_insert hi,Function.update_self,
      Finset.prod_update_of_notMem hi,mul_comm _ (D (f i))]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.prod_insert hi,Function.update_of_ne (show i ≠ j by rintro rfl;exact hi hj)]

def flow (n m u v : ℕ) : Derivation ℂ (R n m) (R n m) :=
  mkDerivation ℂ (σ := CoordIndex n m) <|
    Sum.elim (fun _ => 0) (Sum.elim (fun i => px n i ^ u * py n i ^ v) (fun _ => 0))

@[simp] lemma flow_px (u v : ℕ) (i : Fin m) :
    flow n m u v (px n i) = px n i ^ u * py n i ^ v := mkDerivation_X _ _ _

@[simp] lemma flow_py (u v : ℕ) (i : Fin m) :
    flow n m u v (py n i) = 0 := mkDerivation_X _ _ _

@[simp] lemma flow_zx (u v : ℕ) (i : Fin n) :
    flow n m u v (zx m i) = 0 := mkDerivation_X _ _ _

@[simp] lemma flow_zy (u v : ℕ) (i : Fin n) :
    flow n m u v (zy m i) = 0 := mkDerivation_X _ _ _

lemma flow_mono (u v a b : ℕ) (i : Fin m) :
    flow n m u v (px n i ^ a * py n i ^ b) =
      (a : R n m) * (px n i ^ (a-1+u) * py n i ^ (b+v)) := by
  rw [Derivation.leibniz,Derivation.leibniz_pow,Derivation.leibniz_pow,flow_px,flow_py,
    smul_zero,smul_zero,smul_zero,zero_add,smul_eq_mul,nsmul_eq_mul,smul_eq_mul,pow_add,pow_add]
  ring

def minor (n : ℕ) (a b : Fin m → ℕ) : R n m :=
  (Matrix.of fun i j => px n i ^ a j * py n i ^ b j).det

lemma minor_mem (n : ℕ) (a b : Fin m → ℕ) : minor n a b ∈ altIdeal n m := by
  have he : altIdeal n m = Alternant.alt (px n) (py n) := by
    rw [altIdeal,Alternant.alt]
    exact congrArg Ideal.span (congrArg Set.range (funext (delta_minor n)))
  rw [he,minor,← Matrix.det_transpose]
  exact Alternant.det_mem _ _ a b

lemma deriv_sign {F A : Type*} [CommRing F] [CommRing A] [Algebra F A]
    (D : Derivation F A A) (z : ℤ) (a : A) : D (z * a) = z * D a := by
  rw [D.leibniz,D.map_intCast,smul_zero,add_zero,smul_eq_mul]

lemma flow_minor (n u v : ℕ) (a b : Fin m → ℕ) :
    flow n m u v (minor n a b) =
      ∑ j, (a j : R n m) *
        minor n (Function.update a j (a j-1+u)) (Function.update b j (b j+v)) := by
  simp only [minor,Matrix.det_apply',Matrix.of_apply,map_sum,deriv_sign,deriv_prod,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_update_of_mem (Finset.mem_univ _),flow_mono,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self,
    Function.update_self,Finset.sdiff_singleton_eq_erase]
  have he :
      (∏ i ∈ Finset.univ.erase j, px n (σ i) ^ Function.update a j (a j-1+u) i *
          py n (σ i) ^ Function.update b j (b j+v) i) =
        ∏ i ∈ Finset.univ.erase j, px n (σ i) ^ a i * py n (σ i) ^ b i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1,
      Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [he]
  ring

lemma flow_delta (n u v : ℕ) (d : Box m) : flow n m u v (delta n d) ∈ altIdeal n m := by
  change flow n m u v (minor n (fun j => (d j).1.val) (fun j => (d j).2.val)) ∈ _
  rw [flow_minor]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (minor_mem n _ _)

lemma frac_flow_ratio (u v : ℕ) {i : Fin (count n m)} (hi : i ∈ S) (b : Box m) :
    fracDer (K n m) (flow n m u v) (ratio b (index n m i)) ∈ ordered n m S := by
  let a := (index n m i).val
  have hn : embed n m (delta n a) ≠ 0 := mt embed_zero.mp (index n m i).property
  have h (y x d e : K n m) (hy : y ≠ 0) :
      y⁻¹ ^ 2 * (y * d - x * e) = d / y - (x / y) * (e / y) := by
    field_simp
  rw [ratio,Derivation.leibniz_div,fracDer_algebra,fracDer_algebra,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,h _ _ _ _ hn]
  exact sub_mem (div_mem_one hi (flow_delta n u v b))
    (mul_mem (ratio_mem b hi) (div_mem_one hi (flow_delta n u v a)))

lemma frac_flow_mem (u v : ℕ) {z : K n m} (hz : z ∈ ordered n m S) :
    fracDer (K n m) (flow n m u v) z ∈ ordered n m S := by
  induction hz using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i,hi,b,rfl⟩ := h
    exact frac_flow_ratio u v hi b
  | algebraMap p => rw [fracDer_algebra];exact poly_mem _ _
  | add _ _ _ _ h k => rw [map_add];exact add_mem h k
  | mul x y hx hy h k =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem hx k) (mul_mem hy h)

def chartDer (S : Finset (Fin (count n m))) (u v : ℕ) :
    Derivation ℂ (ordered n m S) (ordered n m S) := by
  let D := fracDer (K n m) (flow n m u v)
  refine Derivation.mk' {
    toFun := fun x => ⟨D x.val,frac_flow_mem u v x.property⟩
    map_add' := fun x y => Subtype.ext (map_add D x.val y.val)
    map_smul' := fun c x => Subtype.ext (map_smul D.toLinearMap c x.val)
  } ?_
  intro x y
  exact Subtype.ext (D.leibniz x.val y.val)

lemma chartDer_poly (u v : ℕ) (p : R n m) :
    chartDer S u v (algebraMap (R n m) (ordered n m S) p) =
      algebraMap (R n m) (ordered n m S) (flow n m u v p) :=
  Subtype.ext (fracDer_algebra (L := K n m) _ _)

end IsoComm.V19.Hilb.Fiber
