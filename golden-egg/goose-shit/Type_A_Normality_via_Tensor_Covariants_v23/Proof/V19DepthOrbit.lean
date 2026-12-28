import Proof.V19DepthAnti
import Proof.V19DepthSample
import Proof.V19Param

/-! # Regular normalized alternating traces and local dual bases -/

noncomputable section
namespace IsoComm.V19.Hilb.Procesi
open Cx Coloring Equiv
open scoped Classical
variable {n m : ℕ} {S : Finset (Fin (count n m))}

lemma perm_ratio (σ : Orderings m) (p : R n m) (b : Box m) :
    perm n σ (embed n m p / embed n m (delta n b)) =
      embed n m (((Perm.sign σ : ℤ) : R n m) * qPoly σ p) / embed n m (delta n b) := by
  rw [map_div₀,perm_embed,perm_embed,delta_perm,map_mul,map_mul,map_intCast]
  rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [h,div_neg,neg_div]

lemma orbit_poly (p : R n m) (b : Box m) :
    orbitSum (embed n m p / embed n m (delta n b)) =
      embed n m (antisym p) / embed n m (delta n b) := by
  simp only [orbitSum,perm_ratio,antisym,map_sum,Finset.sum_div]

lemma orbit_fixed_mul {x : K n m} (hx : fixed x) (y : K n m) :
    orbitSum (x*y) = x * orbitSum y := by
  unfold fixed at hx
  simp only [orbitSum,map_mul,hx,Finset.mul_sum]

lemma orbit_add (x y : K n m) : orbitSum (x+y) = orbitSum x + orbitSum y := by
  simp only [orbitSum,map_add,Finset.sum_add_distrib]

def Traceable (S : Finset (Fin (count n m))) (x : K n m) : Prop :=
  ∀ p : R n m, orbitSum (x * embed n m p) ∈ ordered n m S

lemma extend_trace {x y : K n m} (hy : y ∈ ordered n m S) (hx : Traceable S x) :
    Traceable S (x*y) := by
  induction hy using Algebra.adjoin_induction generalizing x with
  | mem _ h =>
    obtain ⟨j,hj,b,rfl⟩ := h
    intro p
    rw [mul_comm x,mul_assoc,orbit_fixed_mul (ratio_fixed b _)]
    exact mul_mem (ratio_mem _ hj) (hx p)
  | algebraMap r =>
    intro p
    rw [mul_assoc,← map_mul]
    exact hx _
  | add y z _ _ hy hz =>
    intro p
    rw [mul_add,add_mul,orbit_add]
    exact add_mem (hy hx p) (hz hx p)
  | mul y z _ _ hy hz =>
    rw [← mul_assoc]
    exact hz (hy hx)

lemma traceable_ratio (a : ↥S) (p : R n m) :
    Traceable S (embed n m p / embed n m (delta n (index n m a.val).val)) := by
  intro q
  rw [div_mul_eq_mul_div,← map_mul,orbit_poly]
  exact div_mem_one a.property (antisym_mem _)

def weight (a : ↥S) (p : R n m) : K n m :=
  embed n m p / embed n m (delta n (index n m a.val).val)

lemma weight_mem (a : ↥S) (p : R n m) (x : U S) :
    orbitSum (weight a p * x.val) ∈ base n m S := by
  refine ⟨?_,fixed_sum _⟩
  simpa only [map_one,mul_one,weight] using extend_trace x.property (traceable_ratio a p) 1

def normalizedTrace (a : ↥S) (p : R n m) : U S →ₗ[base n m S] base n m S where
  toFun x := ⟨_,weight_mem a p x⟩
  map_add' x y := Subtype.ext (by
    change orbitSum (weight a p * (x.val + y.val)) = _ + _
    rw [mul_add,orbit_add])
  map_smul' r x := Subtype.ext (by
    change orbitSum (weight a p * (r.val * x.val)) = r.val * _
    rw [mul_left_comm,orbit_fixed_mul r.property.2])

lemma weight_formula (a : ↥S) (σ : Orderings m) :
    let s := sep n (index n m a.val).val
    ∑ j, embed n m (s.left j) * perm n σ (weight a (s.right j)) =
      if σ = 1 then 1 else 0 := by
  dsimp only
  simp only [weight,perm_ratio,← mul_div_assoc,← Finset.sum_div,← map_mul,← map_sum,Separator.formula]
  by_cases h : σ = 1
  · rw [ite_eq_left h,ite_eq_left h]
    exact div_self (mt embed_zero.mp (index n m a.val).property)
  · rw [ite_eq_right h,ite_eq_right h,map_zero,zero_div]

abbrev localSep (a : ↥S) := sep n (index n m a.val).val

lemma weighted_sum (a : ↥S) (x : K n m) :
    ∑ j, orbitSum (weight a ((localSep a).right j) * x) *
      embed n m ((localSep a).left j) = x := by
  simp only [orbitSum,Finset.sum_mul,map_mul]
  rw [Finset.sum_comm]
  have he (σ : Orderings m) :
      ∑ j, perm n σ (weight a ((localSep a).right j)) * perm n σ x *
          embed n m ((localSep a).left j) =
        (if σ = 1 then 1 else 0) * perm n σ x := by
    rw [← weight_formula a σ,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm _ (embed n m _),mul_assoc]
  simp only [he,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,perm_one]

theorem local_expand (a : ↥S) (x : U S) :
    ∑ j, normalizedTrace a ((localSep a).right j) x • onChart S ((localSep a).left j) = x := by
  apply (show Function.Injective (ordered n m S).val from fun _ _ h => Subtype.ext h)
  rw [map_sum]
  exact weighted_sum a x.val

end IsoComm.V19.Hilb.Procesi
