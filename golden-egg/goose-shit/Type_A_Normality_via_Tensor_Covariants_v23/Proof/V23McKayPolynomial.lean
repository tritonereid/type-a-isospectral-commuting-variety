import Mathlib.Algebra.Polynomial.Module.TensorProduct
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The two-term presentation over a polynomial extension

For an R[X]-module M let S = R[X] ⊗[R] M. The difference between the
action of X on the two factors embeds S in itself with cokernel M. No
finite generation hypothesis on M as an R-module is needed.
-/

noncomputable section
namespace IsoComm.V23.McKay.PolynomialStep
open CategoryTheory Polynomial PolynomialModule
variable {R : Type} [CommRing R] (M : Type) [AddCommGroup M]
  [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]
set_option maxHeartbeats 500000

def multiplyX (R : Type) [CommRing R] (M : Type) [AddCommGroup M]
    [Module R M] [Module R[X] M] [IsScalarTower R R[X] M] : M →ₗ[R] M :=
  (LinearMap.lsmul R[X] M X).restrictScalars R

def onCoeff (R : Type) [CommRing R] (M : Type) [AddCommGroup M]
    [Module R M] [Module R[X] M] [IsScalarTower R R[X] M] :
    PolynomialModule R M →ₗ[R[X]] PolynomialModule R M where
  toFun := PolynomialModule.map R (multiplyX R M)
  map_add' := map_add _
  map_smul' p q := by simpa using PolynomialModule.map_smul R (multiplyX R M) p q

def difference (R : Type) [CommRing R] (M : Type) [AddCommGroup M]
    [Module R M] [Module R[X] M] [IsScalarTower R R[X] M] :
    PolynomialModule R M →ₗ[R[X]] PolynomialModule R M :=
  (X : R[X]) • LinearMap.id - onCoeff R M

def evaluate (R : Type) [CommRing R] (M : Type) [AddCommGroup M]
    [Module R M] [Module R[X] M] [IsScalarTower R R[X] M] :
    PolynomialModule R M →ₗ[R[X]] M where
  toFun y := PolynomialModule.eval (X : R[X]) (PolynomialModule.map R[X] LinearMap.id y)
  map_add' _ _ := by rw [map_add,map_add]
  map_smul' p y := by
    rw [PolynomialModule.map_smul,PolynomialModule.eval_smul,Polynomial.eval_map]
    simp

variable {M}

lemma evaluate_single (n : ℕ) (m : M) :
    evaluate R M (single R n m) = (X:R[X]) ^ n • m := by
  change PolynomialModule.eval (X : R[X]) (PolynomialModule.map R[X] LinearMap.id
    (single R n m)) = _
  rw [PolynomialModule.map_single,PolynomialModule.eval_single]
  rfl

attribute [-instance] PolynomialModule.instSMul in
lemma difference_single (n : ℕ) (m : M) :
    difference R M (single R n m) =
      single R (n+1) m - single R n ((X:R[X]) • m) := by
  simp only [difference, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  change (X:R[X]) • single R n m - PolynomialModule.map R (multiplyX R M) (single R n m) = _
  rw [PolynomialModule.map_single,← monomial_one_one_eq_X,monomial_smul_single,one_smul,
    Nat.add_comm 1 n,monomial_one_one_eq_X]
  rfl

attribute [-instance] PolynomialModule.instSMul in
theorem inj : Function.Injective (difference R M) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y h
  simp only [difference, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at h
  change (X : R[X]) • y - PolynomialModule.map R (multiplyX R M) y = 0 at h
  rw [sub_eq_zero] at h
  by_contra hn
  have he : y.coeff.support.Nonempty := Finset.ne_empty_iff_nonempty.mp
    (fun e => hn (coeff_injective (Finsupp.support_eq_empty.mp e)))
  let n := y.coeff.support.max' he
  have hz : y.coeff (n+1) = 0 := by
    by_contra hh
    exact Nat.not_succ_le_self n (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hh))
  have h' := congrArg (fun z : PolynomialModule R M => z.coeff (n+1)) h
  change ((X:R[X]) • y).coeff (n+1) = multiplyX R M (y.coeff (n+1)) at h'
  rw [hz,map_zero,← monomial_one_one_eq_X,monomial_smul_apply,ite_eq_left (by omega),
    Nat.add_sub_cancel,one_smul] at h'
  exact Finsupp.mem_support_iff.mp (Finset.max'_mem _ he) h'

theorem onto : Function.Surjective (evaluate R M) := by
  intro x
  exact ⟨single R 0 x,by rw [evaluate_single,pow_zero,one_smul]⟩

lemma zero (z : PolynomialModule R M) : evaluate R M (difference R M z) = 0 := by
  induction z using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | single n m => rw [difference_single,map_sub,evaluate_single,evaluate_single,pow_succ,
      mul_smul,sub_self]

lemma reduce (y : PolynomialModule R M) :
    ∃ z, difference R M z = y - single R 0 (evaluate R M y) := by
  induction y using PolynomialModule.induction_linear with
  | zero => exact ⟨0,by simp [single]⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [map_add,ha,hb,map_add,single_add]; abel⟩
  | single n m =>
    induction n generalizing m with
    | zero => exact ⟨0,by rw [map_zero,evaluate_single,pow_zero,one_smul,sub_self]⟩
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih ((X:R[X]) • m)
      exact ⟨single R n m + z,by
        rw [map_add,difference_single,hz,evaluate_single,evaluate_single,
          pow_succ,mul_smul,sub_add_sub_cancel]⟩

theorem exact : Function.Exact (difference R M) (evaluate R M) := by
  intro y
  constructor
  · intro h
    obtain ⟨z,hz⟩ := reduce y
    rw [h, show single R 0 (0:M) = 0 by simp [single],sub_zero] at hz
    exact ⟨z,hz⟩
  rintro ⟨z,rfl⟩
  exact zero z

end IsoComm.V23.McKay.PolynomialStep
