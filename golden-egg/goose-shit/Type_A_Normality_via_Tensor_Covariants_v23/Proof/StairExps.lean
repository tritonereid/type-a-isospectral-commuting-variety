import Proof.StairPoly

/-!
# Monomials of the polarized expansion
-/

noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial

variable {n m : ℕ}

def exps (z : Idx n m) : VarsR n m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun
    | .inl (t,i) => if i = z.2 t then 1 else 0
    | .inr (.inl i) => z.1 i
    | .inr (.inr _) => 0

@[simp] lemma exps_g (z : Idx n m) (t : Fin m) (i : Fin n) :
    exps z (gVar t i) = if i = z.2 t then 1 else 0 := rfl

@[simp] lemma exps_x (z : Idx n m) (i : Fin n) : exps z (xVar i) = z.1 i := rfl

@[simp] lemma exps_y (z : Idx n m) (i : Fin n) : exps z (yVar i) = 0 := rfl

theorem exps_injective : Function.Injective (exps (n:=n) (m:=m)) := by
  intro z w h
  refine Prod.ext (funext fun i => DFunLike.congr_fun h (xVar i)) (funext fun t => ?_)
  have he := DFunLike.congr_fun h (gVar t (z.2 t))
  simpa using he

lemma exps_mon (z : Idx n m) : monomial (exps z) (1 : ℂ) = mon z.2 z.1 := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_sum_type]
  change C (1 : ℂ) * ((∏ t, ∏ i, X (gVar t i) ^ exps z (gVar t i)) *
    ((∏ i, X (xVar i) ^ exps z (xVar i)) * ∏ i, X (yVar i) ^ exps z (yVar i))) = _
  simp [mon]

end IsoComm.Chart.Stair
