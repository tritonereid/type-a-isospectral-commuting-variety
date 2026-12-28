import Proof.V19DepthLiftY

/-!
# Multiplication by the free second coordinate minus the incidence operator

The matrix of yᵢ − pᵧ in the tautological basis has coefficients in the
chart ring. The divided difference vector maps to the partial evaluation
vector whenever the full incidence test vanishes.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Interpolation
open Matrix
set_option synthInstance.maxHeartbeats 100000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {i : Fin n} {x : U S}
  {I : Ideal (U S)} (a : ↥S)

def succCoeff (l j : Fin m) : U S :=
  coeff a (box a j).1.val ((box a j).2.val + 1) l

lemma next_sum (k j : Fin m) :
    ∑ l, mat a k l * succCoeff a l j = yp S k * mat a k j := by
  unfold succCoeff
  rw [sum_coeff,mat_apply,values,values,pow_succ]
  exact (mul_assoc _ _ _).symm.trans (mul_comm _ _)

def weight (i : Fin n) (v : Fin m → U S) (l : Fin m) : U S :=
  Ye S i * v l - ∑ j, succCoeff a l j * v j

lemma weight_add (i : Fin n) (v w : Fin m → U S) :
    weight a i (v+w) = weight a i v + weight a i w := by
  funext l
  simp only [weight,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_sub_add_comm]

lemma weight_mul (i : Fin n) (v : Fin m → U S) (r : U S) :
    weight a i (fun j => r * v j) = fun l => r * weight a i v l := by
  funext l
  simp only [weight,mul_sub,Finset.mul_sum,mul_left_comm r]

lemma weight_mem (i : Fin n) (v : Fin m → U S) (hv : ∀ l, v l ∈ I) (l : Fin m) :
    weight a i v l ∈ I :=
  I.sub_mem (I.mul_mem_left _ (hv l)) (I.sum_mem fun j _ => I.mul_mem_left _ (hv j))

lemma eval_weight (i : Fin n) (v : Fin m → U S) (k : Fin m) :
    (mat a *ᵥ weight a i v) k = (Ye S i - yp S k) * (mat a *ᵥ v) k := by
  change ∑ l, mat a k l * weight a i v l = _
  simp only [weight,mul_sub,Finset.sum_sub_distrib,sub_mul]
  congr 1
  · exact mat_mul a (Ye S i) v k
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold Matrix.mulVec dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← mul_assoc,← Finset.sum_mul,next_sum]

lemma alpha_eq_weight (hx : x ∈ universal S i) :
    alpha a i x = weight a i (gamma a i x) := by
  apply injective a
  funext k
  rw [eval_alpha,eval_weight,← eval_gamma,(mem_universal _ _).mp hx k,sub_zero]

lemma eval_synth (i : Fin n) (v : Fin m → U S) (k : Fin m) :
    evalZ S i k (synth a i v) = evalZ S i k ((mat a *ᵥ v) k) := by
  unfold synth Matrix.mulVec dotProduct
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,map_mul,eval_mon,
    show evalZ S i k (mat a k j) = mat a k j from (mat_base a k j).indep i _ _]

def retract (i : Fin n) (x : U S) (v : Fin m → U S) : U S :=
  x - synth a i (alpha a i x - weight a i v)

lemma retract_add (i : Fin n) (x y : U S) (v w : Fin m → U S) :
    retract a i (x+y) (v+w) = retract a i x v + retract a i y w := by
  rw [retract,retract,retract,alpha_add,weight_add,add_sub_add_comm,synth_add,
    add_sub_add_comm]

lemma retract_mul (r : U S) (hr : ∀ k, evalX S i k r = r) (x : U S) (v : Fin m → U S) :
    retract a i (r*x) (fun l => r * v l) = r * retract a i x v := by
  have he : (fun l => r * alpha a i x l) - (fun l => r * weight a i v l) =
      fun l => r * (alpha a i x - weight a i v) l := by
    funext l
    rw [Pi.sub_apply,Pi.sub_apply,mul_sub]
  rw [retract,retract,alpha_mul a r hr,weight_mul,he,synth_smul,mul_sub]

lemma retract_zero (i : Fin n) (x : U S) (v : Fin m → U S) :
    retract a i x v ∈ universal S i := by
  apply (mem_universal _ _).mpr
  intro k
  rw [retract,map_sub,eval_synth,mulVec_sub,Pi.sub_apply,eval_alpha,
    eval_weight,map_sub,evalZ_evalX,map_mul,map_sub]
  have h : evalZ S i k (Ye S i) = yp S k := by rw [evalZ,setZ_Ye];rfl
  rw [h,show evalZ S i k (yp S k) = yp S k from (base_yp S k).indep i _ _,
    sub_self,zero_mul,sub_zero,sub_self]

lemma retract_mem {J : Finset (Fin n)} (hi : i ∉ J)
    (hx : x ∈ idealProduct S J) {v : Fin m → U S} (hv : ∀ l, v l ∈ idealProduct S J) :
    retract a i x v ∈ idealProduct S (insert i J) := by
  rw [mem_product_insert a hi]
  refine ⟨sub_mem hx (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ ?_),
    retract_zero a i x v⟩
  rw [Pi.sub_apply]
  exact sub_mem (alpha_mem a (expanded_product a hi hx) l) (weight_mem a i v hv l)

lemma retract_gamma (hx : x ∈ universal S i) : retract a i x (gamma a i x) = x := by
  rw [retract,alpha_eq_weight a hx,sub_self]
  simp [synth]

end IsoComm.V19.Hilb.Interpolation
