import Proof.V19CovLowerPoints
import Proof.V19CovLowerAway

/-!
# An affine family in the fiber of a separating slope chart

The map sends the primary positions to their prescribed values and the
free interpolation coefficients to the coordinates of an affine space.
The last assertion is a surjection of algebras over the residue field.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Lower
open MvPolynomial Curve
open scoped Classical TensorProduct
variable {n m d : ℕ} {k : Type} [Field k]

lemma surj_X {A : Type} [CommRing A] [Algebra k A] (g : A →ₐ[k] MvPolynomial (Fin d) k)
    (h : ∀ l : Fin d, ∃ a, g a = X l) : Function.Surjective g := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨algebraMap k A a,g.commutes a⟩
  | add p q hp hq =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,rfl⟩ := hq
    exact ⟨a+b,map_add g a b⟩
  | mul_X p i hp =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,hb⟩ := h i
    exact ⟨a*b,by rw [map_mul,hb]⟩

lemma tensor_surj {R A : Type} [CommRing R] [CommRing A] [Algebra R k] [Algebra R A]
    (f : A →+* MvPolynomial (Fin d) k)
    (hf : ∀ p : R, f (algebraMap R A p) = C (algebraMap R k p))
    (hx : ∀ l : Fin d, ∃ a, f a = X l) :
    ∃ g : k ⊗[R] A →ₐ[k] MvPolynomial (Fin d) k, Function.Surjective g := by
  let Z := MvPolynomial (Fin d) k
  let u : A →ₐ[R] Z := { f with commutes' := hf }
  let g : k ⊗[R] A →ₐ[k] Z := Algebra.TensorProduct.lift
    (Algebra.ofId k Z) u (fun _ _ => Commute.all _ _)
  refine ⟨g,surj_X g (fun i => ?_)⟩
  obtain ⟨a,ha⟩ := hx i
  refine ⟨1 ⊗ₜ[R] a,?_⟩
  unfold g
  rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  exact ha

variable [Algebra ℂ k]
def specialize (t : ℂ) (f : R n m →ₐ[ℂ] k) (z : Fin m → MvPolynomial (Fin d) k) :
    R n m →ₐ[ℂ] MvPolynomial (Fin d) k :=
  aeval (Sum.elim (Sum.elim (fun i => C (f (zx m i))) (fun i => C (f (zy m i))))
    (Sum.elim (fun i => C (f (primary n t i))) z))

lemma specialized (t : ℂ) (f : R n m →ₐ[ℂ] k) (z : Fin m → MvPolynomial (Fin d) k)
    (hz : ∀ i, ∑ j, C (f (primary n t i)) ^ j.val * z j = C (f (py n i))) (p : R n m) :
    specialize t f z (isoSlope n m t (algebraMap (R n m) (slope n m t) p)) = C (f p) := by
  let u := ((specialize t f z).comp (isoSlope n m t).toAlgHom).comp
    (IsScalarTower.toAlgHom ℂ (R n m) (slope n m t))
  let v := (IsScalarTower.toAlgHom ℂ k (MvPolynomial (Fin d) k)).comp f
  have hv (i : Fin m) : specialize t f z (evaluate n i) = C (f (py n i)) := by
    rw [Curve.evaluate,map_sum]
    simp only [specialize,map_mul,map_pow,px,py,aeval_X,Sum.elim_inl,Sum.elim_inr]
    exact hz i
  have h : u = v := by
    apply MvPolynomial.algHom_ext
    rintro ((i|i)|(i|i))
    · change specialize t f z (isoSlope n m t
        (algebraMap (R n m) (slope n m t) (zx m i))) = C (f (zx m i))
      rw [isoSlope_inc,tilt_zx,param_zx]
      exact aeval_X _ _
    · change specialize t f z (isoSlope n m t
        (algebraMap (R n m) (slope n m t) (zy m i))) = C (f (zy m i))
      rw [isoSlope_inc,tilt_zy,param_zy]
      exact aeval_X _ _
    · change specialize t f z (isoSlope n m t
        (algebraMap (R n m) (slope n m t) (px n i))) = C (f (px n i))
      have he : specialize t f z (px n i) = C (f (primary n t i)) := aeval_X _ _
      rw [isoSlope_px,map_sub,map_mul,hv,he,primary,map_add,map_mul,map_add,map_mul]
      rw [show specialize t f z (C t) = C (f (C t)) by
        rw [show f (C t) = algebraMap ℂ k t from f.commutes t]
        exact (specialize t f z).commutes t]
      rw [add_sub_cancel_right]
    · change specialize t f z (isoSlope n m t
        (algebraMap (R n m) (slope n m t) (py n i))) = C (f (py n i))
      rw [isoSlope_py,hv]
  exact DFunLike.congr_fun h p

theorem slope_family [Algebra (R n m) k] [IsScalarTower ℂ (R n m) k]
    (t : ℂ)
    (ht : ∀ i j : Fin m, algebraMap (R n m) k (primary n t i) =
      algebraMap (R n m) k (primary n t j) →
      algebraMap (R n m) k (py n i) = algebraMap (R n m) k (py n j))
    (hc : (Finset.univ.image fun i : Fin m => algebraMap (R n m) k (primary n t i)).card + d = m) :
    ∃ g : k ⊗[R n m] ↥(slope n m t) →ₐ[k] MvPolynomial (Fin d) k, Function.Surjective g := by
  let f := IsScalarTower.toAlgHom ℂ (R n m) k
  obtain ⟨z,hz,hX⟩ := parameters (fun i => f (primary n t i)) (fun i => f (py n i)) rfl ht hc
  apply tensor_surj ((specialize t f z).comp (isoSlope n m t).toAlgHom).toRingHom
    (specialized t f z hz)
  intro l
  obtain ⟨j,hj⟩ := hX l
  refine ⟨(isoSlope n m t).symm (py n j),?_⟩
  change specialize t f z (isoSlope n m t _) = _
  rw [AlgEquiv.apply_symm_apply]
  exact (show specialize t f z (py n j) = z j from aeval_X _ _).trans hj

end IsoComm.V19.Hilb.Lower
