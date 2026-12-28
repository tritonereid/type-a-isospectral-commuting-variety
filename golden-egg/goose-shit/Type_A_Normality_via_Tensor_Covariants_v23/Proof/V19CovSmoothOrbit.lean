import Proof.V19CovSmoothBase

/-!
# Generators of the invariant chart algebra

Divide an unrestricted polynomial alternant by the chosen minor by
taking the determinant of its interpolation columns. Averaging over
the orderings then treats any invariant regular function on the chart.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Smooth
open Cx Coloring Matrix Interpolation Procesi MvPolynomial
open scoped Classical
variable {n m : ℕ} {S : Finset (Fin (count n m))} (a : ↥S)

def alt (u v : Fin m → ℕ) : A S :=
  (Matrix.of fun i j => col a (u j) (v j) i).det

lemma alt_eq (u v : Fin m → ℕ) :
    (alt a u v).val = weight a (antisym (monomial n u v)) := by
  let M := Matrix.of fun i j => coeff a (u j) (v j) i
  let N := Matrix.of fun (i j : Fin m) => px n i ^ u j * py n i ^ v j
  have e : mat a * M = (inc S).mapMatrix N := by
    ext i j : 1
    change (mat a *ᵥ coeff a (u j) (v j)) i =
      inc S (px n i ^ u j * py n i ^ v j)
    rw [eval_coeff,values,map_mul,map_pow,map_pow]
    rfl
  have h : (inc S (delta n (box a))) * includeBase S (alt a u v) = inc S N.det := by
    rw [← det_mat,alt,RingHom.map_det,RingHom.map_det]
    exact (Matrix.det_mul (mat a) M).symm.trans (congrArg Matrix.det e)
  have h' : embed n m (delta n (box a)) * (alt a u v).val = embed n m N.det :=
    congrArg (fun x : U S => x.val) h
  have e' : antisym (monomial n u v) = N.det := by
    rw [antisym_monomial,Alternant.det,← Matrix.det_transpose]
    rfl
  rw [weight,e']
  exact (eq_div_iff (mt embed_zero.mp (index n m a.val).property)).mpr
    ((mul_comm _ _).trans h')

lemma det_mem {B : Type*} [CommRing B] [Algebra ℂ B] (T : Subalgebra ℂ B)
    (M : Mat B m) (h : ∀ i j, M i j ∈ T) : M.det ∈ T := by
  let M' : Mat T m := Matrix.of fun i j => ⟨M i j,h i j⟩
  have e : M.det = T.val.toRingHom M'.det := by rw [RingHom.map_det]; rfl
  rw [e]
  exact M'.det.property

variable (T : Subalgebra ℂ (K n m))

lemma alt_poly (hx : ∀ i, (sx S i).val ∈ T)
    (hy : ∀ i, (sy S i).val ∈ T) (hc : ∀ u v, (alt a u v).val ∈ T) (p : R n m) :
    weight a (antisym p) ∈ T := by
  suffices h : ∀ u v, weight a (antisym (p * monomial n u v)) ∈ T by
    have h0 : Procesi.monomial n (0 : Fin m → ℕ) 0 = 1 := by simp [Procesi.monomial]
    simpa only [h0,mul_one] using h 0 0
  have hh (p q : R n m) (hp : ∀ σ : Orderings m, qPoly σ p = p)
      (ht : embed n m p ∈ T) (hq : weight a (antisym q) ∈ T) :
      weight a (antisym (p*q)) ∈ T := by
    rw [antisym_mul _ _ hp,weight,map_mul,mul_div_assoc]
    exact mul_mem ht hq
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro u v
    apply hh _ _ (fun σ => (qPoly σ).commutes c) (T.algebraMap_mem c)
    rw [← alt_eq]
    exact hc _ _
  | add p q hp hq =>
    intro u v
    have he (r s : R n m) : antisym (r+s) = antisym r + antisym s := by
      simp [antisym,mul_add,Finset.sum_add_distrib]
    rw [add_mul,he,weight,map_add,add_div]
    exact add_mem (hp u v) (hq u v)
  | mul_X p l hp =>
    intro u v
    rcases l with (i|i)|(k|k)
    · change weight a (antisym (p * zx m i * _)) ∈ _
      rw [mul_comm p,mul_assoc]
      exact hh _ _ (fun σ => q_zx σ i) (hx i) (hp u v)
    · change weight a (antisym (p * zy m i * _)) ∈ _
      rw [mul_comm p,mul_assoc]
      exact hh _ _ (fun σ => q_zy σ i) (hy i) (hp u v)
    · change weight a (antisym (p * px n k * _)) ∈ _
      rw [mul_assoc,mono_px]
      exact hp _ _
    · change weight a (antisym (p * py n k * _)) ∈ _
      rw [mul_assoc,mono_py]
      exact hp _ _

def Tr (x : K n m) : Prop := ∀ p : R n m, orbitSum (x * embed n m p) ∈ T

lemma trace_ext (hr : ∀ j : ↥S, ∀ b, (rat j b).val ∈ T) {x y : K n m}
    (hy : y ∈ ordered n m S) (hx : Tr T x) : Tr T (x*y) := by
  induction hy using Algebra.adjoin_induction generalizing x with
  | mem _ h =>
    obtain ⟨j,hj,b,rfl⟩ := h
    intro p
    rw [mul_comm x,mul_assoc,orbit_fixed_mul (ratio_fixed b _)]
    exact mul_mem (hr ⟨j,hj⟩ b) (hx p)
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

theorem orbit_generated (hx : ∀ i, (sx S i).val ∈ T)
    (hy : ∀ i, (sy S i).val ∈ T) (hc : ∀ u v, (alt a u v).val ∈ T)
    (hr : ∀ j : ↥S, ∀ b, (rat j b).val ∈ T) (x : A S) : x.val ∈ T := by
  have h₁ : Tr T 1 := by
    intro p
    rw [one_mul]
    have h : embed n m p =
        embed n m (p * delta n (box a)) / embed n m (delta n (box a)) := by
      rw [map_mul,mul_div_cancel_right₀ _ (mt embed_zero.mp (index n m a.val).property)]
    rw [h,orbit_poly]
    exact alt_poly a T hx hy hc _
  have h := trace_ext T hr x.property.1 h₁ 1
  have hfix : ∀ σ : Orderings m, perm n σ x.val = x.val := x.property.2
  simp only [map_one,mul_one,one_mul,orbitSum,hfix,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  let c := (Fintype.card (Orderings m) : ℂ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h' := T.mul_mem (T.algebraMap_mem c⁻¹) h
  rw [map_inv₀] at h'
  change (algebraMap ℂ (K n m) c)⁻¹ * ((Fintype.card (Orderings m) : K n m) * x.val) ∈ T at h'
  rw [← map_natCast (algebraMap ℂ (K n m)),inv_mul_cancel_left₀ ((map_ne_zero_iff _ (algebraMap ℂ (K n m)).injective).mpr hc)] at h'
  exact h'

end IsoComm.V19.Hilb.Smooth
