import Proof.V19DepthFrame
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Normal forms in the two-variable polynomial algebra
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


abbrev Plane (T : Type*) [CommRing T] := MvPolynomial (Fin 2) T

def mon (p q : ℕ) : Plane T := X 0 ^ p * X 1 ^ q

lemma mon_eq (u : Fin 2 →₀ ℕ) :
    mon (T:=T) (u 0) (u 1) = monomial u 1 := by
  rw [mon,X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul_monomial,one_mul]
  refine congrArg (fun z => monomial z (1 : T)) ?_
  ext i
  fin_cases i <;> simp

lemma mon_smul (u : Fin 2 →₀ ℕ) (r : T) :
    r • mon (u 0) (u 1) = monomial u r := by
  rw [mon_eq,smul_monomial,smul_eq_mul,mul_one]

lemma plane_induction (f : Plane T) {P : Plane T → Prop}
    (h : ∀ p q, P (mon p q)) (a : ∀ x y, P x → P y → P (x+y))
    (s : ∀ (r : T) x, P x → P (r • x)) : P f := by
  induction f using MvPolynomial.monomial_add_induction_on with
  | C r => simpa [mon,MvPolynomial.smul_eq_C_mul] using s r _ (h 0 0)
  | monomial_add u r y _ _ hy =>
    rw [← mon_smul]
    exact a _ _ (s r _ (h _ _)) hy

def Data.normal (D : Data m T) : Plane T →ₗ[T] Fin m → T :=
  (basisMonomials (Fin 2) T).constr T (fun u => D.c (u 0) (u 1))

lemma Data.normal_mon (D : Data m T) (p q : ℕ) : D.normal (mon p q) = D.c p q := by
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 p + Finsupp.single 1 q
  have h : mon (T:=T) p q = basisMonomials (Fin 2) T u := by
    rw [coe_basisMonomials]
    simp [u,mon,X_pow_eq_monomial,monomial_mul_monomial]
  rw [h,Data.normal,Module.Basis.constr_basis]
  simp [u]

lemma Data.normal_x (D : Data m T) (f : Plane T) :
    D.normal (MvPolynomial.X 0 * f) = D.X *ᵥ D.normal f := by
  induction f using plane_induction with
  | h p q =>
    rw [show MvPolynomial.X 0 * mon p q = mon (T:=T) (p+1) q by unfold mon; ring,
      D.normal_mon,D.normal_mon,D.xcol]
  | a x y hx hy => rw [mul_add,map_add,map_add,mulVec_add,hx,hy]
  | s r x hx => rw [mul_smul_comm,map_smul,map_smul,mulVec_smul,hx]

lemma Data.normal_y (D : Data m T) (f : Plane T) :
    D.normal (MvPolynomial.X 1 * f) = D.Y *ᵥ D.normal f := by
  induction f using plane_induction with
  | h p q =>
    rw [show MvPolynomial.X 1 * mon p q = mon (T:=T) p (q+1) by unfold mon; ring,
      D.normal_mon,D.normal_mon,D.ycol]
  | a x y hx hy => rw [mul_add,map_add,map_add,mulVec_add,hx,hy]
  | s r x hx => rw [mul_smul_comm,map_smul,map_smul,mulVec_smul,hx]

end IsoComm.V19.Hilb.Frame

