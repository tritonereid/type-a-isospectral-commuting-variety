import Proof.V19Param

/-!
# Expansions in one auxiliary point

Coefficients are characterized by invariance under substitutions in the
chosen slot. The expansion predicate records membership of each coefficient
in a given ideal, which allows us to use it on products of other slots.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open MvPolynomial
variable {n m : ℕ} {S : Finset (Fin (count n m))} {i j : Fin n}
  {x y : U S} {I L : Ideal (U S)}

lemma indep.mul (hx : indep i x) (hy : indep i y) : indep i (x*y) :=
  fun u v => by rw [map_mul,hx u v,hy u v]

lemma indep.add (hx : indep i x) (hy : indep i y) : indep i (x+y) :=
  fun u v => by rw [map_add,hx u v,hy u v]

lemma indep.sub (hx : indep i x) (hy : indep i y) : indep i (x-y) :=
  fun u v => by rw [map_sub,hx u v,hy u v]

lemma indep.pow (hx : indep i x) (p : ℕ) : indep i (x^p) :=
  fun u v => by rw [map_pow,hx u v]

lemma indep.sum {ι : Type*} [Fintype ι] {f : ι → U S} (h : ∀ j, indep i (f j)) :
    indep i (∑ j, f j) := by
  intro u v
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j _ => h j u v)

def zpow (S : Finset (Fin (count n m))) (i : Fin n) (p q : ℕ) : U S :=
  Xe S i ^ p * Ye S i ^ q

lemma zpow_indep (S : Finset (Fin (count n m))) (p q : ℕ) (h : j ≠ i) :
    indep i (zpow S j p q) :=
  ((indep_Xe S h).pow p).mul ((indep_Ye S h).pow q)

inductive Expanded (i : Fin n) (I : Ideal (U S)) : U S → Prop
  | atom (p q : ℕ) (x : U S) (hx : x ∈ I) (hi : indep i x) :
      Expanded i I (x * zpow S i p q)
  | add {x y : U S} (hx : Expanded i I x) (hy : Expanded i I y) : Expanded i I (x+y)

namespace Expanded

lemma const (hx : x ∈ I) (hi : indep i x) : Expanded i I x := by
  simpa [zpow] using atom 0 0 x hx hi

lemma mul {M : Ideal (U S)} (h : ∀ a ∈ I, ∀ b ∈ L, a*b ∈ M)
    (hx : Expanded i I x) (hy : Expanded i L y) : Expanded i M (x*y) := by
  induction hx with
  | add _ _ ha hb => rw [add_mul]; exact ha.add hb
  | atom p q x hx hi =>
    induction hy with
    | add _ _ ha hb => rw [mul_add]; exact ha.add hb
    | atom r s y hy hj =>
      rw [mul_mul_mul_comm]
      have he : zpow S i p q * zpow S i r s = zpow S i (p+r) (q+s) := by
        rw [zpow,zpow,zpow,pow_add,pow_add,mul_mul_mul_comm]
      rw [he]
      exact atom _ _ _ (h _ hx _ hy) (hi.mul hj)

lemma mul_left (hx : Expanded i ⊤ x) (hy : Expanded i I y) : Expanded i I (x*y) :=
  hx.mul (fun a _ _ hb => I.mul_mem_left a hb) hy

lemma mul_ideal (hx : Expanded i I x) (hy : Expanded i L y) : Expanded i (I*L) (x*y) :=
  hx.mul (fun _ ha _ hb => Ideal.mul_mem_mul ha hb) hy

lemma all_indep (h : indep i x) : Expanded i ⊤ x := const (Submodule.mem_top) h

lemma Xself (S : Finset (Fin (count n m))) (i : Fin n) : Expanded i ⊤ (Xe S i) := by
  simpa [zpow] using atom 1 0 (1 : U S) (I:=⊤) (i:=i) Submodule.mem_top
    (fun _ _ => map_one _)

lemma Yself (S : Finset (Fin (count n m))) (i : Fin n) : Expanded i ⊤ (Ye S i) := by
  simpa [zpow] using atom 0 1 (1 : U S) (I:=⊤) (i:=i) Submodule.mem_top
    (fun _ _ => map_one _)

lemma poly (S : Finset (Fin (count n m))) (i : Fin n) (p : R n m) :
    Expanded i ⊤ (inc S p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    apply all_indep
    intro a b
    rw [inc_eq,setZ,ZEndo.act_onChart]
    exact congrArg (onChart S) ((put i a b).hom.commutes c)
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p j hp =>
    rw [map_mul]
    refine hp.mul_left ?_
    rcases j with (j|j)|(k|k)
    · by_cases hj : j = i
      · subst j; exact Xself S i
      exact all_indep (indep_Xe S hj)
    · by_cases hj : j = i
      · subst j; exact Yself S i
      exact all_indep (indep_Ye S hj)
    · exact all_indep ((base_xp S k).indep i)
    · exact all_indep ((base_yp S k).indep i)

lemma all (i : Fin n) (x : U S) : Expanded i ⊤ x := by
  rcases x with ⟨x,hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨j,hj,b,rfl⟩ := h
    apply all_indep
    intro u v
    exact Subtype.ext (((put i u v).corr (⟨_,ratio_mem b hj⟩ : U S)).unique
      ((put i u v).corresponds_ratio b _))
  | algebraMap p => exact poly S i p
  | add _ _ _ _ h g => exact h.add g
  | mul _ _ _ _ h g => exact h.mul_left g

end Expanded
end IsoComm.V19.Hilb
