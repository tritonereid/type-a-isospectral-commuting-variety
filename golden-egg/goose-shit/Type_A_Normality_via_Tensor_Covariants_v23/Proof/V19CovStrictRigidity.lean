import Proof.V19CovStrictColumns
import Proof.V19CovFiberAlt

/-!
# The cyclic frame determines every affine chart generator
-/

noncomputable section
namespace IsoComm.V19.Hilb.Strict
open Matrix Module LinearMap Interpolation
open scoped Classical
variable {n m : ℕ} {S : Finset (Fin (count n m))} (a : ↥S)

def columnMat (b : Box m) : Matrix (Fin m) (Fin m) (U S) :=
  Matrix.of fun i j => coeff a (b j).1.val (b j).2.val i

lemma column_det (b : Box m) : (columnMat a b).det = ratioAt a b := by
  have he : mat a * columnMat a b = (inc S).mapMatrix (evalMatrix n b) := by
    ext i j : 1
    change (mat a *ᵥ coeff a (b j).1.val (b j).2.val) i =
      inc S (px n i ^ (b j).1.val * py n i ^ (b j).2.val)
    rw [eval_coeff,values,map_mul,map_pow,map_pow]
    rfl
  apply mul_left_cancel₀ (Interpolation.det_ne a)
  rw [← det_mul,he,← RingHom.map_det,det_ratioAt]
  rfl

lemma ratio_self : ratioAt a (box a) = 1 := by
  apply mul_left_cancel₀ (Interpolation.det_ne a)
  rw [det_ratioAt,mul_one,det_mat]

lemma ratio_mul (j : ↥S) (b : Box m) :
    ratioAt a (box j) * ratioAt j b = ratioAt a b := by
  apply mul_left_cancel₀ (Interpolation.det_ne a)
  rw [← mul_assoc,det_ratioAt,← det_mat,det_ratioAt,det_ratioAt]

variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable {D : Derivation k L L} {u : (Fin m → L) →+ (Fin m → L)}

lemma fixed_det (M : Matrix (Fin m) (Fin m) L) (h : ∀ i j, D (M i j) = 0) :
    D M.det = 0 := by
  rw [Matrix.det_apply',map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [Fiber.deriv_sign, Fiber.deriv_prod]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro j hj
  exact Finset.prod_eq_zero hj (by rw [Function.update_self,h])

variable (f : U S →+* L)

lemma fixed_ratio (h : ∀ p q j, D (f (coeff a p q j)) = 0) (j : ↥S) (b : Box m) :
    D (f (ratioAt j b)) = 0 := by
  have hd (b : Box m) : D (f (ratioAt a b)) = 0 := by
    rw [← column_det,RingHom.map_det]
    exact fixed_det _ (fun i l => h (b l).1.val (b l).2.val i)
  have he : f (ratioAt a (box j)) ≠ 0 := by
    have hp : f (ratioAt a (box j)) * f (ratioAt j (box a)) = 1 := by
      rw [← map_mul,ratio_mul,ratio_self,map_one]
    exact left_ne_zero_of_mul_eq_one hp
  have h' := hd b
  rw [← ratio_mul a j b,map_mul,D.leibniz,hd,smul_zero,add_zero,smul_eq_mul] at h'
  exact (mul_eq_zero.mp h').resolve_left he

set_option synthInstance.maxHeartbeats 100000 in
lemma fixed_chart (c : ℂ) (hu : Connection D u)
    (hr : ∀ p, D (f (inc S p)) = 0)
    (hx : ∀ z, u (act f (tiltedMat a c) z) = act f (tiltedMat a c) (u z))
    (hy : ∀ z, u (act f (monMat a 0 1) z) = act f (monMat a 0 1) (u z))
    (hv : u (f ∘ coeff a 0 0) = 0) :
    ∀ x : U S, D (f x) = 0 := by
  have h := fixed_columns a c f hu (hr _) hx hy hv
  rintro ⟨x,hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem _ h' =>
    obtain ⟨j,hj,b,rfl⟩ := h'
    exact fixed_ratio a f h ⟨j,hj⟩ b
  | algebraMap p => exact hr p
  | add x y hx hy ih jh =>
    change D (f ((⟨x,hx⟩ : U S) + ⟨y,hy⟩)) = 0
    rw [map_add,map_add,ih,jh,add_zero]
  | mul x y hx hy ih jh =>
    change D (f ((⟨x,hx⟩ : U S) * ⟨y,hy⟩)) = 0
    rw [map_mul,D.leibniz,ih,jh,smul_zero,smul_zero,add_zero]

end IsoComm.V19.Hilb.Strict
