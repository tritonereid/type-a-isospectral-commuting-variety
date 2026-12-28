import Proof.WordCollapse
import Proof.RowSlope
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Vanishing along a pair and the Euler operators

The arc condition persists under arbitrary auxiliary coefficients and
higher-order perturbations of both columns. Applying one Euler derivative
uses at most one order of vanishing.
-/

noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial
variable {n m d : ℕ} {i j : Fin n} {P Q : PolyR n m}

structure Order (i j : Fin n) (d : ℕ) (P : PolyR n m) : Prop where
  vanish : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (Z : VarsR n m → Polynomial A),
    (∀ s, (Z s).coeff 0 = (Z (Word.collapse i j s)).coeff 0) →
    Polynomial.X ^ d ∣ aeval Z P

lemma order_of_pair (h : PairDivisible d P) (hij : i ≠ j) : Order i j d P := by
  constructor
  intro A _ _ Z hz
  have hf (s) : Polynomial.X ∣ Z s - Z (Word.collapse i j s) := by
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_sub,hz,sub_self]
  choose D hD using hf
  let W : VarsR n m → Polynomial A := fun s =>
    if Word.collapse i j s = s then Z s else D s
  have he (s) : Z s = Z (Word.collapse i j s) + Polynomial.X * D s := by
    rw [← hD, add_sub_cancel]
  have hw : pairArc i j W = Z := by
    funext s
    rcases s with ⟨a,k⟩|k|k <;> by_cases hk : k = j
    · subst k
      simpa [pairArc,W,Word.collapse,CRT.merge,gVar,hij] using (he (gVar a j)).symm
    · simp [pairArc,W,Word.collapse,CRT.merge,gVar,hk]
    · subst k
      simpa [pairArc,W,Word.collapse,CRT.merge,xVar,hij] using (he (xVar j)).symm
    · simp [pairArc,W,Word.collapse,CRT.merge,xVar,hk]
    · subst k
      simpa [pairArc,W,Word.collapse,CRT.merge,yVar,hij] using (he (yVar j)).symm
    · simp [pairArc,W,Word.collapse,CRT.merge,yVar,hk]
  rw [← hw]
  exact h.lift hij W

lemma Order.weaken {k : ℕ} (h : Order i j d P) (hk : k ≤ d) : Order i j k P :=
  ⟨fun Z hz => dvd_trans (pow_dvd_pow _ hk) (h.vanish Z hz)⟩

lemma Order.sub (h : Order i j d P) (g : Order i j d Q) : Order i j d (P-Q) := by
  constructor
  intro A _ _ Z hz
  rw [map_sub]
  exact dvd_sub (h.vanish Z hz) (g.vanish Z hz)

lemma Order.mul (h : Order i j d P) (Q : PolyR n m) : Order i j d (Q*P) := by
  constructor
  intro A _ _ Z hz
  rw [map_mul]
  exact dvd_mul_of_dvd_right (h.vanish Z hz) _

section
variable {A : Type} [CommRing A] [Algebra ℂ A] {σ : Type}

def vary (Z D : σ → Polynomial A) (s : σ) : Polynomial (Polynomial A) :=
  (Z s).map Polynomial.C + Polynomial.X *
    (Polynomial.C Polynomial.X * (D s).map Polynomial.C)

omit [Algebra ℂ A] in
lemma vary_zero (Z D : σ → Polynomial A) (s : σ) :
    (vary Z D s).coeff 0 = Polynomial.C ((Z s).coeff 0) := by
  simp [vary,Polynomial.coeff_map]

lemma swap_vary (Z D : σ → Polynomial A) (R : MvPolynomial σ ℂ) :
    Polynomial.Bivariate.swap (aeval (vary Z D) R) =
      Row.ray Z ((Polynomial.X : Polynomial A) • D) R := by
  induction R using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C,Row.ray,aeval_C,Polynomial.algebraMap_apply,
      Polynomial.algebraMap_apply,Polynomial.Bivariate.swap_C_C]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add]
  | mul_X _ s h =>
    rw [map_mul,map_mul,h,aeval_X,map_mul,Row.ray,aeval_X]
    simp only [vary,map_add,map_mul,Polynomial.Bivariate.swap_map_C,
      Polynomial.Bivariate.swap_X,Polynomial.Bivariate.swap_Y,
      Pi.smul_apply,smul_eq_mul]
    ring

lemma Order.slope (h : Order i j (d+1) P)
    (Z D : VarsR n m → Polynomial A)
    (hz : ∀ s, (Z s).coeff 0 = (Z (Word.collapse i j s)).coeff 0) :
    Polynomial.X ^ d ∣ Row.slope Z D P := by
  have hv : ∀ s, (vary Z D s).coeff 0 =
      (vary Z D (Word.collapse i j s)).coeff 0 := by
    intro s
    rw [vary_zero,vary_zero,hz]
  have hh := map_dvd Polynomial.Bivariate.swap (h.vanish _ hv)
  rw [swap_vary,map_pow,Polynomial.Bivariate.swap_Y,← map_pow] at hh
  have hs : Polynomial.X ^ (d+1) ∣ Row.slope Z ((Polynomial.X : Polynomial A) • D) P := by
    obtain ⟨q,hq⟩ := hh
    exact ⟨q.coeff 1,by rw [Row.slope,hq,Polynomial.coeff_C_mul]⟩
  rw [Row.slope_smul_direction] at hs
  apply Polynomial.X_pow_dvd_iff.mpr
  intro k hk
  rw [← Polynomial.coeff_X_mul]
  exact Polynomial.X_pow_dvd_iff.mp hs (k+1) (by omega)

def along [DecidableEq σ] (Z : σ → A) (v : σ) (s : σ) := if s = v then Z s else 0

lemma slope_euler [DecidableEq σ] (Z : σ → A) (v : σ) (R : MvPolynomial σ ℂ) :
    Row.slope Z (along Z v) R = aeval Z (X v * pderiv v R) := by
  induction R using MvPolynomial.induction_on with
  | C z => simp
  | add _ _ h k => rw [Row.slope_add,h,k,map_add,mul_add,map_add]
  | mul_X _ s h =>
    rw [Row.slope_mul_X,h,pderiv_mul]
    by_cases e : s = v
    · subst s
      simp only [along,↓reduceIte,pderiv_X_self,map_mul,map_add,aeval_X,map_one]
      ring
    · simp only [along,e,↓reduceIte,pderiv_X_of_ne e,map_mul,map_add,aeval_X,map_zero]
      ring

end

lemma Order.euler (h : Order i j (d+1) P) (v : VarsR n m) :
    Order i j d (X v * pderiv v P) := by
  constructor
  intro A _ _ Z hz
  rw [← slope_euler]
  exact h.slope _ _ hz

end IsoComm.Chart.Stair
