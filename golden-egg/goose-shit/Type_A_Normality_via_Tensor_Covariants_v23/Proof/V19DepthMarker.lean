import Proof.V19DepthAltLine
import Proof.BasedPerm

/-!
# A polynomial separator from the determinant generation theorem

Place the alternant in front of the diagonal monomial of a matrix of
indeterminates. Each pair condition then follows from the two equal
columns of the specialized alternant. The generated expression will
separate the identity from all the other permutation matrices.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Procesi
open MvPolynomial Chart Chart.Row
variable {m : ℕ}

def alt (b : Box m) : PolyR m m :=
  Alternant.minor (Row.x (r:=m)) Row.y b

def mark (b : Box m) : PolyR m m := alt b * ∏ j, v j j

lemma alt_eq (b : Box m) : alt b = includeCoeff m (Alternant.minor first second b) := by
  unfold alt Alternant.minor
  symm
  simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,include_first,include_second]
    using Alternant.map_det (includeCoeff m).toRingHom first second
      (fun i => (b i).1.val) (fun i => (b i).2.val)

lemma diagonal_weight (m : ℕ) :
    IsWeightedHomogeneous (columnWeight m m) (∏ j : Fin m, v j j) (fun _ => 1) := by
  have h := IsWeightedHomogeneous.prod Finset.univ (fun j : Fin m => v j j)
    (fun j => Pi.single j (1 : ℕ)) (w:=columnWeight m m)
    (fun j _ => isWeightedHomogeneous_X ℂ (columnWeight m m) (.inl (j,j)))
  rwa [Finset.univ_sum_single (fun _ : Fin m => (1 : ℕ))] at h

lemma mark_weight (b : Box m) :
    IsWeightedHomogeneous (columnWeight m m) (mark b) (fun _ => 1) := by
  rw [mark,alt_eq]
  have h₀ : IsWeightedHomogeneous (columnWeight m m)
      (includeCoeff m (Alternant.minor first second b)) 0 :=
    (coeff_generated _).weight
  simpa only [zero_add] using h₀.mul (diagonal_weight m)

lemma mark_pair (b : Box m) : PairDivisible 1 (mark b) := by
  intro i j hij g a t c u w
  let f := (Polynomial.evalRingHom (0 : ℂ)).comp
    (aeval (R:=ℂ) (pairVar i j g a t c u w)).toRingHom
  have hx : f (Row.x i) = f (Row.x j) := by
    simp [f,Row.x,pairVar,hij]
  have hy : f (Row.y i) = f (Row.y j) := by
    simp [f,Row.y,pairVar,hij]
  rw [pow_one,Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero]
  change f (mark b) = 0
  rw [mark,map_mul,alt,Alternant.minor,Alternant.map_det,Alternant.det]
  apply mul_eq_zero_of_left
  exact Matrix.det_zero_of_column_eq hij (fun k => by simp [hx,hy])

theorem mark_generated (b : Box m) : Generated 1 (mark b) :=
  generation_iff.mpr ⟨mark_weight b,mark_pair b⟩

end IsoComm.V19.Hilb.Procesi
