import Proof.V19CovSource
import Proof.V19CovWeyl

/-!
# Equivariant contraction on tensor words

One extra matrix coefficient is obtained by contraction against the first
pair of slots. Partial trace identities make the equivariance explicit.
-/
noncomputable section
namespace IsoComm.V19.FFT
open Matrix Cov Reynolds
variable {n m : ℕ} {N : Type} [CommRing N]

def slice (T : Tensor n (m+1) N) (r s : Word n m) : Mat n N :=
  Matrix.of fun a b => T (Fin.cons a r) (Fin.cons b s)

def cap (P : Mat n N) (T : Tensor n (m+1) N) : Tensor n m N :=
  Matrix.of fun r s => (slice T r s * P).trace

lemma cap_apply (P : Mat n N) (T : Tensor n (m+1) N) (r s : Word n m) :
    cap P T r s = ∑ i, ∑ j, T (Fin.cons i r) (Fin.cons j s) * P j i := by
  simp only [cap,Matrix.of_apply,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,slice]

lemma cap_single (P : Mat n N) (r s : Word n m) (i j : Fin n) (a : N) :
    cap P (single (Fin.cons i r) (Fin.cons j s) a) = single r s (P j i * a) := by
  ext t u
  have he (i j : Fin n) (r s : Word n m) :
      (Fin.cons i r : Word n (m+1)) = Fin.cons j s ↔ i = j ∧ r = s := by
    change (Fin.consEquiv (fun _ : Fin (m+1) => Fin n)) (i,r) =
      (Fin.consEquiv (fun _ : Fin (m+1) => Fin n)) (j,s) ↔ _
    rw [Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  rw [cap_apply]
  simp only [Matrix.single_apply,he,ite_mul,zero_mul]
  by_cases hr : r = t
  · by_cases hs : s = u
    · simp [hr,hs,ite_and,Finset.sum_ite_eq,mul_comm]
    · simp [hs]
  · simp [hr]

lemma slice_left (a : Mat n N) (A : Tensor n m N) (T : Tensor n (m+1) N)
    (r s : Word n m) :
    slice (insertAt 0 0 a A * T) r s = ∑ w, A r w • (a * slice T w s) := by
  ext i j
  rw [slice,Matrix.of_apply,Matrix.mul_apply,
    ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Fin n)),Fintype.sum_prod_type,
    Finset.sum_comm,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fin.consEquiv_apply,insertAt_apply,Fin.cons_zero,Fin.removeNth_zero,Fin.tail_cons,
    slice,Matrix.of_apply]
  ring

lemma slice_right (a : Mat n N) (A : Tensor n m N) (T : Tensor n (m+1) N)
    (r s : Word n m) :
    slice (T * insertAt 0 0 a A) r s = ∑ w, A w s • (slice T r w * a) := by
  ext i j
  rw [slice,Matrix.of_apply,Matrix.mul_apply,
    ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Fin n)),Fintype.sum_prod_type,
    Finset.sum_comm,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fin.consEquiv_apply,insertAt_apply,Fin.cons_zero,Fin.removeNth_zero,Fin.tail_cons,
    slice,Matrix.of_apply]
  ring

lemma cap_left (P a : Mat n N) (A : Tensor n m N) (T : Tensor n (m+1) N) :
    cap P (insertAt 0 0 a A * T) = A * cap (P*a) T := by
  ext r s
  rw [cap,Matrix.of_apply,slice_left,Matrix.sum_mul,trace_sum,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_comm,
    trace_mul_cycle' P a,cap,Matrix.of_apply]

lemma cap_right (P a : Mat n N) (A : Tensor n m N) (T : Tensor n (m+1) N) :
    cap P (T * insertAt 0 0 a A) = cap (a*P) T * A := by
  ext r s
  rw [cap,Matrix.of_apply,slice_right,Matrix.sum_mul,trace_sum,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,Matrix.mul_assoc,mul_comm,cap,Matrix.of_apply]

variable [Algebra ℂ N]

def capLin (P : Mat n N) : Tensor n (m+1) N →ₗ[ℂ] Tensor n m N where
  toFun := cap P
  map_add' T S := by
    ext r s
    simp only [cap_apply,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c T := by
    ext r s
    simp only [cap_apply,Matrix.smul_apply,smul_mul_assoc,RingHom.id_apply,Finset.smul_sum]

lemma map_cap (φ : N ≃ₐ[ℂ] N) (P : Mat n N) (T : Tensor n (m+1) N) :
    φ.mapMatrix (cap P T) = cap (φ.mapMatrix P) (φ.mapMatrix T) := by
  ext r s
  simp only [AlgEquiv.mapMatrix_apply,Matrix.map_apply,cap_apply,map_sum,map_mul]

def act (ρ : Action n ℂ N) (m : ℕ) (g : GL (Fin n) ℂ) :
    Tensor n m N →ₗ[ℂ] Tensor n m N where
  toFun T := power ((algebraMap ℂ N).mapMatrix g.val) m * (ρ g).mapMatrix T *
    power ((algebraMap ℂ N).mapMatrix (g⁻¹).val) m
  map_add' _ _ := by rw [map_add,mul_add,add_mul]
  map_smul' _ _ := by rw [map_smul,Matrix.mul_smul,Matrix.smul_mul]; rfl

lemma act_eq (ρ : Action n ℂ N) (g : GL (Fin n) ℂ) (T : Tensor n m N) :
    act ρ m g T = power ((algebraMap ℂ N).mapMatrix g.val) m * (ρ g).mapMatrix T *
      power ((algebraMap ℂ N).mapMatrix (g⁻¹).val) m := rfl

lemma fixed_iff (ρ : Action n ℂ N) (T : Tensor n m N) :
    T ∈ fixed (act ρ m) ↔ T ∈ space ρ m := by
  constructor
  · intro h g
    have hh := congrArg (· * power ((algebraMap ℂ N).mapMatrix g.val) m) (h g)
    rwa [act_eq,Matrix.mul_assoc,← power_mul,← map_mul,Units.inv_mul,map_one,power_one,
      mul_one] at hh
  · intro h g
    rw [act_eq,h g,Matrix.mul_assoc,← power_mul,← map_mul,Units.mul_inv,map_one,
      power_one,mul_one]

lemma cap_inter {ρ : Action n ℂ N} {P : Mat n N} (hp : Equivariant ρ P)
    (g : GL (Fin n) ℂ) (T : Tensor n (m+1) N) :
    capLin P (act ρ (m+1) g T) = act ρ m g (capLin P T) := by
  change cap P _ = act ρ m g (cap P T)
  rw [act_eq,act_eq,power_succ 0,power_succ 0 _,
    cap_right,cap_left,map_cap]
  rw [Matrix.mul_assoc ((algebraMap ℂ N).mapMatrix (g⁻¹).val) P,
    ← hp g,← Matrix.mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]

def scale (z : N) : Tensor n m N →ₗ[ℂ] Tensor n m N where
  toFun T := z • T
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _

lemma scale_inter {ρ : Action n ℂ N} {z : N} (hz : ∀ g, ρ g z = z)
    (g : GL (Fin n) ℂ) (T : Tensor n m N) :
    scale z (act ρ m g T) = act ρ m g (scale z T) := by
  have e : (ρ g).mapMatrix (z • T) = z • (ρ g).mapMatrix T := by
    ext r s
    change ρ g (z * T r s) = z * ρ g (T r s)
    rw [map_mul,hz]
  change z • _ = act ρ m g (z • T)
  rw [act_eq,act_eq,e,Matrix.mul_smul,Matrix.smul_mul]

def includeTensor (N : Type) [CommRing N] [Algebra ℂ N] :
    Tensor n m ℂ →ₗ[ℂ] Tensor n m N :=
  (Algebra.ofId ℂ N).mapMatrix.toLinearMap

lemma includeTensor_apply (T : Tensor n m ℂ) (r s : Word n m) :
    includeTensor N T r s = algebraMap ℂ N (T r s) := rfl

def plain (n m : ℕ) (g : GL (Fin n) ℂ) : Tensor n m ℂ →ₗ[ℂ] Tensor n m ℂ :=
  (LinearMap.mulRight ℂ (power (g⁻¹).val m)).comp (LinearMap.mulLeft ℂ (power g.val m))

lemma plain_eq (g : GL (Fin n) ℂ) (T : Tensor n m ℂ) :
    plain n m g T = power g.val m * T * power (g⁻¹).val m := rfl

lemma plain_fixed {T : Tensor n m ℂ} (hT : T ∈ fixed (plain n m)) :
    T ∈ Weyl.span n m := by
  apply Weyl.schur_weyl
  intro g
  have he := congrArg (· * power g.val m) (hT g)
  rw [plain_eq,Matrix.mul_assoc,← power_mul,Units.inv_mul,power_one,mul_one] at he
  exact he.symm

lemma plain_adj (g : GL (Fin n) ℂ) (T S : Tensor n m ℂ) :
    (matrixPairing _).form (plain n m g T) S =
      (matrixPairing _).form T (plain n m (star g) S) := by
  have h (g : GL (Fin n) ℂ) : (power g.val m)ᴴ = power (star g).val m := by
    ext r s
    simp only [conjTranspose_apply,power_apply,← starRingEnd_apply,map_prod]
    rfl
  rw [plain_eq,plain_eq,matrix_adj_right,matrix_adj,h,h,star_inv,Matrix.mul_assoc]

lemma include_inter (ρ : Action n ℂ N) (g : GL (Fin n) ℂ) (T : Tensor n m ℂ) :
    includeTensor N (plain n m g T) = act ρ m g (includeTensor N T) := by
  have hp (g : GL (Fin n) ℂ) : (algebraMap ℂ N).mapMatrix (power g.val m) =
      power ((algebraMap ℂ N).mapMatrix g.val) m :=
    Matrix.ext fun r s => (power_base _ _ _ _).symm
  have hf : (ρ g).mapMatrix (includeTensor N T) = (algebraMap ℂ N).mapMatrix T :=
    Matrix.ext fun r s => (ρ g).commutes _
  change (algebraMap ℂ N).mapMatrix (plain n m g T) = _
  rw [plain_eq,map_mul,map_mul,hp,hp,act_eq,hf]

def constants (ρ : Action n ℂ N) (S : Submodule ℂ (Tensor n m N))
    (hS : ∀ T ∈ Weyl.span n m, includeTensor N T ∈ S) :
    Source (act ρ m) S where
  space := Tensor n m ℂ
  act := plain n m
  form := matrixPairing _
  adj := plain_adj
  image := includeTensor N
  inter := include_inter ρ
  bound _ h := hS _ (plain_fixed h)

end IsoComm.V19.FFT
