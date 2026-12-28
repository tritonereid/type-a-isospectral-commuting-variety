import Proof.WalkArc
import Proof.StairExps

/-!
# Extracting the coefficient at a collapsed pair of columns

Collapse both matrix and first coordinates, retaining the second ones.
The order bound yields a power of the difference of the second
coordinates in every resulting coefficient.
-/

noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial
variable {n m d : ℕ} {i j : Fin n} {P : PolyR n m}
variable {S : Finset (Idx n m)} {F : Idx n m → MvPolynomial (Fin n) ℂ}

def special (i j : Fin n) (s : VarsR n m) : Polynomial (PolyR n m) :=
  Polynomial.C (X (Word.collapse i j s)) - if s = yVar j then Polynomial.X else 0

lemma special_zero (i j : Fin n) (s : VarsR n m) :
    (special i j s).coeff 0 = X (Word.collapse i j s) := by
  unfold special
  split <;> simp

lemma special_eval (i j : Fin n) (P : PolyR n m) :
    (aeval (special i j) P).eval (X (yVar i) - X (yVar j)) =
      rename (Pivot.colour i j) P := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C,Polynomial.algebraMap_apply,Polynomial.eval_C,rename_C,algebraMap_eq]
  | add _ _ h k => rw [map_add,Polynomial.eval_add,h,k,map_add]
  | mul_X _ s h =>
    rw [map_mul,Polynomial.eval_mul,h,aeval_X,map_mul,rename_X]
    refine congrArg (HMul.hMul _) ?_
    rcases s with ⟨u,k⟩|k|k <;> by_cases hk : k = j <;>
      simp [special,Word.collapse,Pivot.colour,gVar,xVar,yVar,hk,CRT.merge]

theorem Order.special (h : Order i j d P) :
    (X (yVar i) - X (yVar j))^d ∣ rename (Pivot.colour i j) P := by
  have hz (s : VarsR n m) : (Stair.special i j s).coeff 0 =
      (Stair.special i j (Word.collapse i j s)).coeff 0 := by
    rw [special_zero,special_zero]
    rcases s with ⟨u,k⟩|k|k <;> by_cases hk : k = j <;>
      simp [Word.collapse,gVar,xVar,yVar,hk,CRT.merge]
  have hh := map_dvd (Polynomial.evalRingHom (X (yVar i) - X (yVar j))) (h.vanish _ hz)
  simpa only [Polynomial.coe_evalRingHom,Polynomial.eval_pow,Polynomial.eval_X,
    special_eval] using hh

def fuse (i j : Fin n) (z : Idx n m) := (exps z).mapDomain (Pivot.colour i j)

lemma rename_second (i j : Fin n) (Q : MvPolynomial (Fin n) ℂ) :
    rename (Pivot.colour (r:=m) i j) (rename yVar Q) = rename yVar Q := by
  rw [rename_rename]
  rfl

lemma sub_fuse (S : Finset (Idx n m)) (F : Idx n m → MvPolynomial (Fin n) ℂ)
    (i j : Fin n) :
    Project.substPoly (yEmbedding n m) (rename (Pivot.colour i j) (poly S F)) =
      ∑ z ∈ S, monomial (fuse i j z) (F z) := by
  rw [poly,map_sum,map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_mul,rename_second,← exps_mon z,rename_monomial]
  exact Word.sub_mono (fun k => by rw [Pivot.colour_y,exps_y]) _

theorem Order.coeff (h : Order i j d (poly S F)) (a : Idx n m) :
    (X i - X j)^d ∣ ∑ z ∈ S, if fuse i j a = fuse i j z then F z else 0 := by
  let e := Project.substPoly (yEmbedding n m)
  have hh := map_dvd e h.special
  have he : e ((X (yVar i) - X (yVar j))^d) =
      C ((X i - X j)^d : MvPolynomial (Fin n) ℂ) := by
    have hz (k : Fin n) : e (X (yVar k)) = C (X k) :=
      (aeval_X _ _).trans (Project.subst_in (yEmbedding n m) k)
    rw [map_pow,map_sub,hz,hz,map_pow,map_sub]
  rw [he] at hh
  obtain ⟨Q,hq⟩ := hh
  have hs := (sub_fuse S F i j).symm.trans hq
  have hs' := congrArg (fun R : MvPolynomial (VarsR n m) (MvPolynomial (Fin n) ℂ) => R.coeff (fuse i j a)) hs
  simp only [coeff_sum,coeff_monomial,coeff_C_mul] at hs'
  exact ⟨_,hs'⟩

end IsoComm.Chart.Stair
