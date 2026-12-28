import Proof.RowCollapse
import Proof.AcyclicSplit

/-!
# Explicit splittings by integration

After clearing one denominator, the integral of the alternating polarization
along the affine path is an inverse on the image of the Koszul differential
in every degree above the number of surviving columns.
-/

noncomputable section
namespace IsoComm.Chart.Row.Contraction

open MvPolynomial Quadrature Acyclic

variable {n r q d : ℕ} {P : PolyR n r} {a b : Fin r}
variable (H : Contraction n) (f : Frame r q)

theorem integrate (hp : Form d f.u P) (hz : ∀ i, subst (f.plug i) P = 0)
    (h1 : (H.family f P).eval 1 = 0) :
    (∑ i ∈ Finset.range (n*d+1), (C (weight (n*d) i) : Coeff n) •
      subst (relation f.a f.b) (H.step (i : ℂ) f P)) = H.D ^ (n*d) • P := by
  have he := Quadrature.polynomial (H.family f P) (H.family_degree f hp.generated)
  rw [h1,H.family_zero f hp.generated,zero_sub] at he
  rw [← neg_neg (H.D ^ (n*d) • P),he,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [H.step_derivative _ f hp hz, map_natCast, smul_neg, smul_eq, include_C,
    Algebra.smul_def, algebraMap_eq]

def integral (d : ℕ) (hab : a ≠ b) (q : ℕ) :
    (products n d a b).K q →ₗ[Coeff n] (products n d a b).K (q+1) :=
  ∑ i ∈ Finset.range (n*d+1), (C (weight (n*d) i) : Coeff n) • H.stepMap (i : ℂ) d hab q

theorem integral_inverts (d : ℕ) (hab : a ≠ b) (q : ℕ)
    (S : Finset (Fin n)) (hS : S.card ≤ q) (h : H.annihilates S)
    (P : (products n d a b).K (q+1)) :
    (products n d a b).differential q
      (H.integral d hab q ((products n d a b).differential q P)) =
      H.D ^ (n*d) • (products n d a b).differential q P := by
  let f := frame hab q
  have hp : Form d (nextSlots f.u) P.val := by
    change Form d (nextSlots (Fin.natAdd r : Fin q → Fin (r+q))) _
    rw [next_natAdd]
    exact ⟨P.property.1, P.property.2.1, P.property.2.2⟩
  let Q := (products n d a b).differential q P
  have hq : Form d f.u Q.val := ⟨Q.property.1,Q.property.2.1,Q.property.2.2⟩
  have he := H.integrate f hq (fun i => f.plug_boundary i hp) (H.family_boundary_zero f S hS h hp)
  apply Subtype.ext
  simp only [integral, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Submodule.coe_sum, SetLike.val_smul]
  exact he

theorem splitAt (p : Ideal (Coeff n)) [p.IsPrime] (hp : H.D ∉ p)
    (d : ℕ) (hab : a ≠ b) (q : ℕ)
    (S : Finset (Fin n)) (hS : S.card ≤ q) (h : H.annihilates S) :
    SplitAt p ((products n d a b).differential q) := by
  refine ⟨H.D ^ (n*d), ?_, H.integral d hab q, H.integral_inverts d hab q S hS h⟩
  exact fun he => hp (Ideal.IsPrime.mem_of_pow_mem inferInstance _ he)

end IsoComm.Chart.Row.Contraction
