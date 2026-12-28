import Proof.V19DepthBasis
import Proof.V19DepthExpansion

/-!
# Alternant numerators in the universal ideal on every chart
-/

noncomputable section
namespace IsoComm.V19.Hilb.Incidence
open Cx
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {i : Fin n}

open Matrix Interpolation

/-- Polynomial numerators that vanish on all incidences involving the i-th point. -/
def num (m : ℕ) (i : Fin n) : Ideal (R n m) :=
  altIdeal n m ⊓ ⨅ k : Fin m, RingHom.ker (graph i k).toRingHom

lemma mem_num {p : R n m} :
    p ∈ num m i ↔ p ∈ altIdeal n m ∧ ∀ k, graph i k p = 0 := by
  rw [num,Submodule.mem_inf,Submodule.mem_iInf]
  rfl

variable (a : ↥S) (i : Fin n)

def monPoly (j : Fin m) : R n m :=
  zx m i ^ (box a j).1.val * zy m i ^ (box a j).2.val

def upd (p q : ℕ) (j : Fin m) : R n m :=
  ((evalMatrix n (box a)).updateCol j (fun k => px n k ^ p * py n k ^ q)).det

lemma graph_upd (k : Fin m) (p q : ℕ) (j : Fin m) : graph i k (upd a p q j) = upd a p q j := by
  let f := (graph i k).toRingHom
  unfold upd
  change f _ = _
  rw [RingHom.map_det]
  congr 1
  ext r s : 1
  change graph i k _ = _
  by_cases hs : s = j <;> simp [hs,evalMatrix]

def corr (p q : ℕ) : R n m :=
  delta n (box a) * (zx m i ^ p * zy m i ^ q) - ∑ j, monPoly a i j * upd a p q j

theorem corr_mem (p q : ℕ) : corr a i p q ∈ num m i := by
  rw [mem_num]
  constructor
  · exact sub_mem (Ideal.mul_mem_right _ _ (delta_mem _ _))
      (sum_mem fun j _ => Ideal.mul_mem_left _ _ (update_mem a p q j))
  intro k
  simp only [corr,map_sub,map_sum,map_mul,map_pow,graph_delta,graph_zx,graph_zy,
    graph_upd,monPoly,sub_eq_zero]
  let v : Fin m → R n m := fun k => px n k ^ p * py n k ^ q
  have he := congrFun ((evalMatrix n (box a)).mulVec_cramer v) k
  rw [Pi.smul_apply,smul_eq_mul,mulVec,dotProduct] at he
  refine he.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [cramer_apply]
  rfl

lemma inc_upd (p q : ℕ) (j : Fin m) :
    (mat a).cramer (values S p q) j = inc S (upd a p q j) := by
  rw [Matrix.cramer_apply,upd,RingHom.map_det]
  congr 1
  ext k l : 1
  change (mat a).updateCol j _ k l =
    inc S (((evalMatrix n (box a)).updateCol j (fun k => px n k ^ p * py n k ^ q)) k l)
  rw [Matrix.updateCol_apply,Matrix.updateCol_apply]
  by_cases hl : l = j
  · rw [ite_eq_left hl,ite_eq_left hl,map_mul,map_pow,map_pow]
    rfl
  · rw [ite_eq_right hl,ite_eq_right hl]
    rfl

def diff (x : U S) : U S :=
  (mat a).det * x - ∑ j, mon a i j * (mat a).cramer (fun k => evalZ S i k x) j

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000

lemma diff_add (x y : U S) : diff a i (x+y) = diff a i x + diff a i y := by
  have h : (fun k => evalZ S i k (x+y)) =
      (fun k => evalZ S i k x) + (fun k => evalZ S i k y) := by
    funext k
    exact map_add _ _ _
  rw [diff,diff,diff,h,map_add]
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,add_sub_add_comm]

lemma diff_atom (p q : ℕ) (r : U S) (hr : indep i r) :
    diff a i (r * zpow S i p q) = r * inc S (corr a i p q) := by
  have h : (fun k => evalZ S i k (r * zpow S i p q)) = r • values S p q := by
    funext k
    rw [evalZ,zpow,map_mul,map_mul,hr,map_pow,map_pow,setZ_Xe,setZ_Ye]
    rfl
  have hu (j) : inc S (monPoly a i j) = mon a i j := by
    rw [monPoly,map_mul,map_pow,map_pow]
    rfl
  rw [diff,h,map_smul,corr,map_sub,map_mul,map_sum,mul_sub,det_mat]
  simp only [map_mul,map_pow,hu,Pi.smul_apply,smul_eq_mul,inc_upd,Finset.mul_sum]
  congr 1
  · rw [mul_left_comm]
    rfl
  · exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem numerator {x : U S} (hx : x ∈ universal S i) :
    inc S (delta n (box a)) * x ∈ (num m i).map (inc S) := by
  have he : (fun k => evalZ S i k x) = 0 := funext ((mem_universal x i).mp hx)
  suffices diff a i x ∈ (num m i).map (inc S) by
    simpa [diff,he,det_mat] using this
  clear he hx
  induction Expanded.all i x with
  | add _ _ hx hy => rw [diff_add]; exact add_mem hx hy
  | atom p q r _ hr =>
    rw [diff_atom a i p q r hr]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (corr_mem a i p q))

end IsoComm.V19.Hilb.Incidence
