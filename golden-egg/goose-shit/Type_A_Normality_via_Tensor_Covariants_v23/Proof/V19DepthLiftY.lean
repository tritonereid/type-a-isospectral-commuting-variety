import Proof.V19DepthIntersection

/-!
# Interpolation and divided differences retaining a free second coordinate

At each pₖ first substitute only xᵢ and keep yᵢ free. The result and
its difference quotient relative to the full substitution both have
coordinates in the tautological chart basis. No denominators in the
auxiliary variables enter these coordinates.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Matrix
set_option synthInstance.maxHeartbeats 100000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {i : Fin n} {x : U S}
  {I : Ideal (U S)}

def evalX (S : Finset (Fin (count n m))) (i : Fin n) (k : Fin m) :=
  setZ S i (px n k) (zy m i)

lemma evalX_base (S : Finset (Fin (count n m))) (i : Fin n) (k : Fin m) (p : B n m) :
    evalX S i k (inc S (byMap n m p)) = inc S (byMap n m p) := by
  rw [inc_eq,evalX,setZ,ZEndo.act_onChart]
  have h : (put i (px n k) (zy m i)).hom.comp (byMap n m) = byMap n m := by
    apply MvPolynomial.algHom_ext
    rintro (j|l)
    · by_cases h : j = i <;> simp [h,put,zy]
    · simp only [AlgHom.comp_apply,byMap_p,ZEndo.snd]
  exact congrArg (onChart S) (DFunLike.congr_fun h p)

lemma evalX_smul (i : Fin n) (k : Fin m) (p : B n m) (x : U S) :
    evalX S i k (p • x) = p • evalX S i k x := by
  rw [← IsScalarTower.algebraMap_smul (R n m) p,
    ← IsScalarTower.algebraMap_smul (R n m) p (evalX S i k x),
    Algebra.smul_def,Algebra.smul_def]
  change evalX S i k (inc S (byMap n m p) * x) = inc S (byMap n m p) * _
  rw [map_mul,evalX_base]

lemma evalX_zpow (S : Finset (Fin (count n m))) (i : Fin n) (k : Fin m) (p q : ℕ) :
    evalX S i k (zpow S i p q) = xp S k ^ p * Ye S i ^ q := by
  rw [zpow,evalX,map_mul,map_pow,map_pow,setZ_Xe,setZ_Ye]
  rfl

lemma evalZ_evalX (i : Fin n) (k : Fin m) (x : U S) :
    evalZ S i k (evalX S i k x) = evalZ S i k x := by
  induction Expanded.all i x with
  | atom p q x _ hi =>
    rw [map_mul,show evalX S i k x = x from hi _ _,evalX_zpow,
      map_mul,map_mul,map_mul,Interpolation.eval_zpow,map_pow,map_pow,
      show evalZ S i k (xp S k) = xp S k from (base_xp S k).indep i _ _,
      evalZ,setZ_Ye]
    rfl
  | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]

lemma Ye_sub_ne (S : Finset (Fin (count n m))) (i : Fin n) (k : Fin m) :
    Ye S i - yp S k ≠ 0 := by
  rw [sub_ne_zero]
  change inc S (zy m i) ≠ inc S (py n k)
  apply (inc_inj S).ne
  unfold zy py
  exact (MvPolynomial.X_injective (R:=ℂ)).ne (by intro h; cases h)

namespace Interpolation
variable (a : ↥S)

lemma mat_mul (c : U S) (v : Fin m → U S) (k : Fin m) :
    (mat a *ᵥ (fun l => c * v l)) k = c * (mat a *ᵥ v) k := by
  unfold Matrix.mulVec dotProduct
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma partial_exists (hx : Expanded i I x) :
    ∃ v : Fin m → U S, (∀ l, v l ∈ I) ∧ (∀ k, (mat a *ᵥ v) k = evalX S i k x) := by
  induction hx with
  | atom p q x hx hi =>
    refine ⟨fun l => (x * Ye S i ^ q) * coeff a p 0 l,
      fun l => I.mul_mem_right _ (I.mul_mem_right _ hx),fun k => ?_⟩
    rw [mat_mul,eval_coeff,values,pow_zero,mul_one,map_mul,
      show evalX S i k x = x from hi _ _,evalX_zpow,mul_assoc,mul_comm (Ye S i ^ q)]
  | add _ _ hx hy =>
    obtain ⟨v,hv,hv'⟩ := hx
    obtain ⟨w,hw,hw'⟩ := hy
    exact ⟨v+w,fun l => I.add_mem (hv l) (hw l),
      fun k => by rw [mulVec_add,Pi.add_apply,map_add,hv',hw']⟩

lemma bare_difference (i : Fin n) (p q : ℕ) :
    ∃ v : Fin m → U S, ∀ k, evalX S i k (zpow S i p q) - evalZ S i k (zpow S i p q) =
      (Ye S i - yp S k) * (mat a *ᵥ v) k := by
  simp only [evalX_zpow,eval_zpow,values]
  induction q with
  | zero => exact ⟨0, fun k => by simp⟩
  | succ q ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨(fun l => Ye S i * v l) + coeff a p q,fun k => ?_⟩
    rw [mulVec_add,Pi.add_apply,mat_mul,eval_coeff,values,pow_succ,pow_succ,
      mul_add,mul_left_comm (Ye S i - yp S k),← hv]
    ring

lemma difference_exists (hx : Expanded i I x) :
    ∃ v : Fin m → U S, (∀ l, v l ∈ I) ∧ (∀ k, evalX S i k x - evalZ S i k x =
      (Ye S i - yp S k) * (mat a *ᵥ v) k) := by
  induction hx with
  | atom p q x hx hi =>
    obtain ⟨v,hv⟩ := bare_difference a i p q
    refine ⟨fun l => x * v l,fun l => I.mul_mem_right _ hx,fun k => ?_⟩
    rw [map_mul,map_mul,show evalX S i k x = x from hi _ _,
      show evalZ S i k x = x from hi _ _,← mul_sub,hv,mat_mul,mul_left_comm]
  | add _ _ hx hy =>
    obtain ⟨v,hv,hv'⟩ := hx
    obtain ⟨w,hw,hw'⟩ := hy
    exact ⟨v+w,fun l => I.add_mem (hv l) (hw l),fun k => by
      rw [mulVec_add,Pi.add_apply,map_add,map_add,add_sub_add_comm,hv',hw',mul_add]⟩

def alpha (i : Fin n) (x : U S) := (partial_exists a (Expanded.all i x)).choose
def gamma (i : Fin n) (x : U S) := (difference_exists a (Expanded.all i x)).choose

lemma eval_alpha (i : Fin n) (x : U S) (k : Fin m) :
    (mat a *ᵥ alpha a i x) k = evalX S i k x :=
  (partial_exists a (Expanded.all i x)).choose_spec.2 k

lemma eval_gamma (i : Fin n) (x : U S) (k : Fin m) :
    evalX S i k x - evalZ S i k x = (Ye S i - yp S k) * (mat a *ᵥ gamma a i x) k :=
  (difference_exists a (Expanded.all i x)).choose_spec.2 k

lemma alpha_mem (hx : Expanded i I x) (l : Fin m) : alpha a i x l ∈ I := by
  obtain ⟨v,hv,he⟩ := partial_exists a hx
  have h : alpha a i x = v := injective a (funext fun k => (eval_alpha a i x k).trans (he k).symm)
  rw [h]
  exact hv l

lemma gamma_mem (hx : Expanded i I x) (l : Fin m) : gamma a i x l ∈ I := by
  obtain ⟨v,hv,he⟩ := difference_exists a hx
  have h : gamma a i x = v := injective a (funext fun k => mul_left_cancel₀ (Ye_sub_ne S i k)
    ((eval_gamma a i x k).symm.trans (he k)))
  rw [h]
  exact hv l

lemma alpha_add (i : Fin n) (x y : U S) :
    alpha a i (x+y) = alpha a i x + alpha a i y := by
  apply injective a
  funext k
  rw [eval_alpha,mulVec_add,Pi.add_apply,eval_alpha,eval_alpha,map_add]

lemma alpha_mul (r : U S) (hr : ∀ k, evalX S i k r = r) (x : U S) :
    alpha a i (r*x) = fun l => r * alpha a i x l := by
  apply injective a
  funext k
  rw [eval_alpha,mat_mul,eval_alpha,map_mul,hr]

lemma gamma_add (i : Fin n) (x y : U S) :
    gamma a i (x+y) = gamma a i x + gamma a i y := by
  apply injective a
  funext k
  apply mul_left_cancel₀ (Ye_sub_ne S i k)
  rw [← eval_gamma,mulVec_add,Pi.add_apply,mul_add,← eval_gamma,← eval_gamma,
    map_add,map_add,add_sub_add_comm]

lemma gamma_mul (r : U S) (hr : ∀ k, evalX S i k r = r) (hx : x ∈ universal S i) :
    gamma a i (r*x) = fun l => r * gamma a i x l := by
  apply injective a
  funext k
  apply mul_left_cancel₀ (Ye_sub_ne S i k)
  rw [← eval_gamma,mat_mul,mul_left_comm (Ye S i - yp S k),← eval_gamma,
    map_mul,map_mul,(mem_universal _ _).mp hx k,mul_zero,sub_zero,sub_zero,hr]

end Interpolation
end IsoComm.V19.Hilb
