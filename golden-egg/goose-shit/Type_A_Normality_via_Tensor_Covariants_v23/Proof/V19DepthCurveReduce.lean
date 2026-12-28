import Proof.V19DepthCurve

/-! # Vanishing of chart denominators after one-variable interpolation -/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open Matrix
variable {n m : ℕ}

open Polynomial in
lemma reduce {A : Type*} [CommRing A] [Nontrivial A] (x : Fin m → A) (f : A[X]) :
    ∃ c : Fin m → A, ∀ i, eval (x i) f = ∑ j : Fin m, x i ^ j.val * c j := by
  let q : A[X] := ∏ j, (X - C (x j))
  let p := f %ₘ q
  refine ⟨fun k => p.coeff k.val,fun i => ?_⟩
  have hq : q.natDegree = m := by
    simp [q,natDegree_finsetProd_X_sub_C_eq_card]
  have h1 : q ≠ 1 := by
    intro h
    rw [h,natDegree_one] at hq
    exact (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)) hq.symm
  have hp : p.natDegree < m := by
    rw [← hq]
    exact natDegree_modByMonic_lt _ (monic_prod_X_sub_C x _) h1
  have hz : eval (x i) q = 0 := by
    unfold q
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have he : eval (x i) f = eval (x i) p := by
    simp [p,modByMonic_eq_sub_mul_div,hz]
  rw [he,eval_eq_sum_range' hp,
    ← Fin.sum_univ_eq_sum_range (fun j => p.coeff j * x i ^ j)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

open Polynomial in
lemma reduce_column (n m a b : ℕ) :
    ∃ c : Fin m → R n m, ∀ i : Fin m,
      px n i ^ a * evaluate n i ^ b = ∑ j : Fin m, px n i ^ j.val * c j := by
  let f : (R n m)[X] := ∑ j : Fin m, X ^ j.val * C (py n j)
  have he (i : Fin m) : eval (px n i) f = evaluate n i := by
    simp only [f,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C,evaluate]
  obtain ⟨c,hc⟩ := reduce (px n) (X^a * f^b)
  refine ⟨c,fun i => ?_⟩
  have h := hc i
  rwa [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_pow,he] at h

theorem param_dvd (n : ℕ) (b : Box m) :
    delta n (powers m) ∣ param n m (delta n b) := by
  choose c hc using fun j => reduce_column n m (b j).1.val (b j).2.val
  let M := Matrix.of fun l j => c j l
  have he : (param n m).mapMatrix (evalMatrix n b) = evalMatrix n (powers m) * M := by
    ext i j : 1
    change param n m (px n i ^ (b j).1.val * py n i ^ (b j).2.val) = _
    rw [map_mul,map_pow,map_pow,param_px,param_py,hc,vandermonde_eq,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [vandermonde_apply]; rfl
  refine ⟨M.det,?_⟩
  rw [delta,delta,AlgHom.map_det,he,Matrix.det_mul]

lemma param_power (n m : ℕ) : param n m (delta n (powers m)) = delta n (powers m) := by
  have he : (param n m).mapMatrix (evalMatrix n (powers m)) = evalMatrix n (powers m) := by
    rw [vandermonde_eq]
    ext i j : 1
    change param n m (vandermonde _ _ _) = _
    rw [vandermonde_apply,map_pow,param_px]
  rw [delta,AlgHom.map_det,he]

lemma decode_ratio (n : ℕ) (b : Box m) : ∃ f : R n m,
    (decode n m f).val = ratio b (index n m (xindex n m)) := by
  obtain ⟨f,hf⟩ := param_dvd n b
  refine ⟨f,?_⟩
  have hh : decode n m (delta n (powers m)) = inc (xs n m) (delta n (powers m)) := by
    rw [← decode_param,param_power]
  have he := congrArg (decode n m) hf
  rw [decode_param,map_mul,hh,mul_comm] at he
  rw [ratio,index_x]
  apply (eq_div_iff (mt embed_zero.mp (powers_ne n m))).mpr
  exact congrArg (fun x : XChart n m => x.val) he.symm

lemma decode_surjective (n m : ℕ) : Function.Surjective (decode n m) := by
  rintro ⟨x,hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨j,hj,b,rfl⟩ := h
    obtain rfl := Finset.mem_singleton.mp hj
    obtain ⟨p,hp⟩ := decode_ratio n b
    exact ⟨p,Subtype.ext hp⟩
  | algebraMap p => exact ⟨param n m p,decode_param p⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨p,hp⟩ := hx
    obtain ⟨q,hq⟩ := hy
    exact ⟨p+q,by rw [map_add,hp,hq]; rfl⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨p,hp⟩ := hx
    obtain ⟨q,hq⟩ := hy
    exact ⟨p*q,by rw [map_mul,hp,hq]; rfl⟩

end IsoComm.V19.Hilb.Curve
