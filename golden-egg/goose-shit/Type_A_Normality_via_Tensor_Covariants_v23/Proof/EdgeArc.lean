import Proof.EdgeGen
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Prime.Lemmas

/-!
# Three orders of vanishing on two displacement vectors
-/

noncomputable section
namespace IsoComm.Three
open MvPolynomial

variable {r s d e : ℕ}

def arcX (l : Fin 3) (i : Fin r) : Polynomial (EP r) :=
  if l = 0 then Polynomial.X * Polynomial.C (x i) else Polynomial.C (x i)

def arcY (l : Fin 3) (i : Fin r) : Polynomial (EP r) :=
  if l = 1 then Polynomial.X * Polynomial.C (y i)
  else if l = 2 then Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)
  else Polynomial.C (y i)

def edgeArc (l : Fin 3) : EP r →ₐ[ℂ] Polynomial (EP r) :=
  aeval (Sum.elim (arcX l) (Sum.elim (arcY l) (fun i => Polynomial.C (z r i))))

@[simp] theorem edgeArc_x (l : Fin 3) (i : Fin r) : edgeArc l (x i) = arcX l i := aeval_X _ _
@[simp] theorem edgeArc_y (l : Fin 3) (i : Fin r) : edgeArc l (y i) = arcY l i := aeval_X _ _
@[simp] theorem edgeArc_z (l : Fin 3) (i : Fin 2) :
    edgeArc l (z r i) = Polynomial.C (z r i) := aeval_X _ _

theorem edgeArc_C (l : Fin 3) (a : ℂ) :
    edgeArc l (C a : EP r) = Polynomial.C (C a) := by
  rw [edgeArc,aeval_C,Polynomial.algebraMap_apply,algebraMap_eq]

def Good (d : ℕ) (P : EP r) : Prop := ∀ l : Fin 3, Polynomial.X ^ d ∣ edgeArc l P

variable {P Q : EP r}

theorem Good.add (h : Good d P) (k : Good d Q) : Good d (P+Q) := by
  intro l; rw [map_add]; exact dvd_add (h l) (k l)

theorem Good.sub (h : Good d P) (k : Good d Q) : Good d (P-Q) := by
  intro l; rw [map_sub]; exact dvd_sub (h l) (k l)

theorem Good.mul (h : Good d P) (k : Good e Q) : Good (d+e) (P*Q) := by
  intro l; rw [map_mul,pow_add]; exact mul_dvd_mul (h l) (k l)

theorem edgeArc_wedge (l : Fin 3) (i j : Fin r) :
    edgeArc l (wedge i j) = Polynomial.X * Polynomial.C (wedge i j) := by
  fin_cases l <;> simp [wedge,arcX,arcY] <;> ring

theorem good_wedge (i j : Fin r) : Good 1 (wedge i j) := by
  intro l; rw [pow_one,edgeArc_wedge]; exact dvd_mul_right _ _

theorem good_cube (i j k : Fin r) : Good 1 (cube i j k) := by
  intro l
  rw [pow_one,Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero]
  fin_cases l <;> simp [cube,arcX,arcY]

theorem Edge.good (h : Edge d P) : Good d P := by
  induction h with
  | zero => intro l; rw [map_zero]; exact dvd_zero _
  | base => intro l; rw [pow_zero]; exact one_dvd _
  | add _ _ h k => exact h.add k
  | wedge i j _ h => exact h.mul (good_wedge i j)
  | cube i j k _ h => exact h.mul (good_cube i j k)

theorem edgeArc_transform (l : Fin 3) (L : Fin r → Fin s → ℂ) (P : EP r) :
    edgeArc l (transform L P) = Polynomial.map (transform L).toRingHom (edgeArc l P) := by
  have hx (i : Fin r) :
      edgeArc l (transform L (x i)) = Polynomial.map (transform L).toRingHom (edgeArc l (x i)) := by
    simp only [transform_x,edgeArc_x,map_sum,map_mul,edgeArc_C]
    by_cases h : l = 0 <;> simp [arcX,h,Finset.sum_mul] 
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  have hy (i : Fin r) :
      edgeArc l (transform L (y i)) = Polynomial.map (transform L).toRingHom (edgeArc l (y i)) := by
    simp only [transform_y,edgeArc_y,map_sum,map_mul,edgeArc_C]
    by_cases h : l = 1
    · simp [arcY,h,Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => ?_
      ring
    by_cases h' : l = 2 <;> simp [arcY,h,h',Finset.sum_mul,mul_add,Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  have hz (i : Fin 2) :
      edgeArc l (transform L (z r i)) = Polynomial.map (transform L).toRingHom (edgeArc l (z r i)) := by
    simp
  have he : (edgeArc l).comp (transform L) =
      (Polynomial.mapAlgHom (transform L)).comp (edgeArc l) := by
    apply MvPolynomial.algHom_ext
    rintro (i | (i | i))
    · exact hx i
    · exact hy i
    · exact hz i
  exact DFunLike.congr_fun he P

theorem Good.transform (L : Fin r → Fin s → ℂ) (h : Good d P) :
    Good d (Three.transform L P) := by
  intro l
  rw [edgeArc_transform]
  have he := map_dvd (Polynomial.mapRingHom (Three.transform L).toRingHom) (h l)
  simpa using he

theorem Good.cancel_wedge {i j : Fin r} (hne : wedge i j ≠ 0)
    (h : Good (d+1) (wedge i j * P)) : Good d P := by
  intro l
  have hd := h l
  rw [map_mul,edgeArc_wedge,pow_succ',mul_assoc,mul_dvd_mul_iff_left Polynomial.X_ne_zero] at hd
  refine Polynomial.prime_X.pow_dvd_of_dvd_mul_left _ ?_ hd
  rw [Polynomial.X_dvd_iff,Polynomial.coeff_C_zero]
  exact hne

end IsoComm.Three
