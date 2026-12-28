import Proof.Density
import Proof.Finite
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Lifting a commuting pair through the finite spectrum map

The universal ordered eigenvalues satisfy the characteristic equations of
all linear pencils. They are integral over the entries. Given any commuting
pair, the vanishing theorem for the unordered pair places its evaluation
kernel in the image of the finite map. Lying-over gives a complex point of
the ordered ring lying over it.
-/

noncomputable section
open Polynomial Matrix
namespace IsoComm.Density

variable {n : ℕ}

private theorem poly_ext_value (P Q : (Coord n)[X])
    (h : ∀ p : Param n, P.map (value p).toRingHom = Q.map (value p).toRingHom) :
    P = Q := by
  ext i p
  have he := congrArg (fun q : ℂ[X] => q.coeff i) (h p)
  simp only [coeff_map] at he
  exact he

theorem charpoly_combo (n : ℕ) (u v : ℂ) :
    (u • Xmat n + v • Ymat n).charpoly =
      ∏ i : Fin n, (X - C (u • eigA i + v • eigB i)) := by
  apply poly_ext_value
  intro p
  rw [← Matrix.charpoly_map]
  change ((value p).mapMatrix (u • Xmat n + v • Ymat n)).charpoly = _
  rw [map_add, map_smul, map_smul]
  change (u • diagHom p.1 p.2.1 + v • diagHom p.1 p.2.2).charpoly = _
  rw [← map_smul, ← map_smul, ← map_add]
  change (p.1.val * diagonal (u • p.2.1 + v • p.2.2) * (p.1⁻¹).val).charpoly = _
  rw [Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal,
    Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  change _ = X - C (value p (u • eigA i + v • eigB i))
  rw [map_add, map_smul, map_smul]
  rfl

theorem charpoly_X (n : ℕ) :
    (Xmat n).charpoly = ∏ i : Fin n, (X - C (eigA i)) := by
  simpa only [one_smul, zero_smul, add_zero] using charpoly_combo n 1 0

theorem charpoly_Y (n : ℕ) :
    (Ymat n).charpoly = ∏ i : Fin n, (X - C (eigB i)) := by
  simpa only [one_smul, zero_smul, zero_add] using charpoly_combo n 0 1

/-- A point of the ordered closure records all characteristic pencils. -/
theorem charpoly_point (φ : Coord n →ₐ[ℂ] ℂ) (u v : ℂ) :
    (u • φ.mapMatrix (Xmat n) + v • φ.mapMatrix (Ymat n)).charpoly =
      ∏ i : Fin n, (X - C (u * φ (eigA i) + v * φ (eigB i))) := by
  rw [← map_smul, ← map_smul, ← map_add]
  change ((u • Xmat n + v • Ymat n).map φ.toRingHom).charpoly = _
  rw [Matrix.charpoly_map, charpoly_combo, Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  change X - C (φ (u • eigA i + v • eigB i)) = _
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

abbrev IJ (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)
abbrev Entries (n : ℕ) := MvPolynomial (IJ n) ℂ

def twoMatrices {R : Type*} (A B : Matrix (Fin n) (Fin n) R) : IJ n → R
  | .inl (i,j) => A i j
  | .inr (i,j) => B i j

/-- Ring map forgetting the ordering on the geometric side. -/
def forget (n : ℕ) : Entries n →ₐ[ℂ] Coord n :=
  MvPolynomial.aeval (twoMatrices (Xmat n) (Ymat n))

private theorem integral_root {R S : Type*} [CommRing R] [Nontrivial R]
    [CommRing S] [Algebra R S] (M : Matrix (Fin n) (Fin n) R)
    (d : Fin n → S) (h : (M.map (algebraMap R S)).charpoly =
        ∏ i, (X - C (d i))) (i : Fin n) : IsIntegral R (d i) := by
  refine ⟨M.charpoly, M.charpoly_monic, ?_⟩
  rw [eval₂_eq_eval_map, ← Matrix.charpoly_map, h, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [eval_sub, eval_X, eval_C, sub_self])

/-- Induction on the generators of the reduced coordinate ring. -/
@[elab_as_elim]
theorem coord_induction {motive : Coord n → Prop} (z : Coord n)
    (xEntry : ∀ i j, motive (Xmat n i j))
    (yEntry : ∀ i j, motive (Ymat n i j))
    (a : ∀ i : Fin n, motive (eigA i))
    (b : ∀ i : Fin n, motive (eigB i))
    (scalar : ∀ r : ℂ, motive (algebraMap ℂ (Coord n) r))
    (add : ∀ u v, motive u → motive v → motive (u + v))
    (mul : ∀ u v, motive u → motive v → motive (u * v)) : motive z := by
  rcases z with ⟨f,hf⟩
  change f ∈ Algebra.adjoin ℂ (generators n) at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact xEntry i j
    · exact yEntry i j
    · exact a i
    · exact b i
  | algebraMap r => exact scalar r
  | add x y hx hy h₁ h₂ => exact add ⟨x,hx⟩ ⟨y,hy⟩ h₁ h₂
  | mul x y hx hy h₁ h₂ => exact mul ⟨x,hx⟩ ⟨y,hy⟩ h₁ h₂

theorem forget_integral (n : ℕ) : (forget n).toRingHom.IsIntegral := by
  let : Algebra (Entries n) (Coord n) := (forget n).toRingHom.toAlgebra
  let U : Matrix (Fin n) (Fin n) (Entries n) :=
    Matrix.of fun i j => MvPolynomial.X (.inl (i,j))
  let V : Matrix (Fin n) (Fin n) (Entries n) :=
    Matrix.of fun i j => MvPolynomial.X (.inr (i,j))
  have hU : U.map (algebraMap (Entries n) (Coord n)) = Xmat n := by
    apply Matrix.ext
    intro i j
    exact MvPolynomial.aeval_X (R := ℂ) (twoMatrices (Xmat n) (Ymat n)) (.inl (i,j))
  have hV : V.map (algebraMap (Entries n) (Coord n)) = Ymat n := by
    apply Matrix.ext
    intro i j
    exact MvPolynomial.aeval_X (R := ℂ) (twoMatrices (Xmat n) (Ymat n)) (.inr (i,j))
  intro z
  change IsIntegral (Entries n) z
  induction z using coord_induction with
  | xEntry i j =>
    rw [← hU, Matrix.map_apply]
    exact isIntegral_algebraMap
  | yEntry i j =>
    rw [← hV, Matrix.map_apply]
    exact isIntegral_algebraMap
  | a i => exact integral_root U eigA (by rw [hU, charpoly_X]) i
  | b i => exact integral_root V eigB (by rw [hV, charpoly_Y]) i
  | scalar r =>
    rw [← (forget n).commutes r]
    exact isIntegral_algebraMap
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb

private theorem lift_point {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A]
    [Algebra ℂ B] [Algebra.FiniteType ℂ B] (i : A →ₐ[ℂ] B) (hi : i.toRingHom.IsIntegral)
    (f : A →ₐ[ℂ] ℂ) (hf : RingHom.ker i.toRingHom ≤ RingHom.ker f.toRingHom) :
    ∃ g : B →ₐ[ℂ] ℂ, ∀ a, g (i a) = f a := by
  let : Algebra A B := i.toRingHom.toAlgebra
  have : Algebra.IsIntegral A B := algebraMap_isIntegral_iff.mp hi
  have : (RingHom.ker f.toRingHom).IsMaximal := RingHom.ker_isMaximal_of_surjective _
    (fun c => ⟨algebraMap ℂ A c, f.commutes c⟩)
  obtain ⟨Q,hQ,hQf⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := B) (RingHom.ker f.toRingHom) hf
  let _ : Field (B ⧸ Q) := Ideal.Quotient.field Q
  have : Module.Finite ℂ (B ⧸ Q) := finite_of_finite_type_of_isJacobsonRing ℂ (B ⧸ Q)
  let h : (B ⧸ Q) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  let g : B →ₐ[ℂ] ℂ := h.comp (Ideal.Quotient.mkₐ ℂ Q)
  refine ⟨g, ?_⟩
  intro a
  have ha : a - algebraMap ℂ A (f a) ∈ Q.under A := by
    rw [hQf, RingHom.mem_ker]
    change f (a - algebraMap ℂ A (f a)) = 0
    rw [map_sub, f.commutes]
    exact sub_self (f a)
  have hiQ : i a - algebraMap ℂ B (f a) ∈ Q := by
    change i (a - algebraMap ℂ A (f a)) ∈ Q at ha
    rwa [map_sub, i.commutes] at ha
  have hg : g (i a - algebraMap ℂ B (f a)) = 0 := by
    change h (Ideal.Quotient.mk Q _) = _
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hiQ, map_zero]
  rw [map_sub, g.commutes, sub_eq_zero] at hg
  exact hg

def entryEval (A B : Sq n) : Entries n →ₐ[ℂ] ℂ := MvPolynomial.aeval (twoMatrices A B)

theorem entryEval_curve (P : Entries n) :
    OnCurves (fun s : Pair n => entryEval s.1 s.2 P) := by
  intro M N
  refine ⟨MvPolynomial.aeval (twoMatrices M N) P, ?_⟩
  intro t
  change eval t (MvPolynomial.aeval (twoMatrices M N) P) =
    entryEval (spec t M) (spec t N) P
  rw [← coe_aeval_eq_eval]
  have h : (aeval t).comp (MvPolynomial.aeval (twoMatrices M N)) =
      entryEval (spec t M) (spec t N) := by
    ext s
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, entryEval, MvPolynomial.aeval_X]
    rcases s with ⟨i,j⟩ | ⟨i,j⟩ <;> rfl
  exact DFunLike.congr_fun h P

lemma eval_forget (s : Param n) : (value s).comp (forget n) = entryEval (x s) (y s) := by
  ext v
  rw [AlgHom.comp_apply, forget, MvPolynomial.aeval_X, entryEval, MvPolynomial.aeval_X]
  rcases v with ⟨i,j⟩ | ⟨i,j⟩ <;> rfl

/-- Every commuting pair underlies a complex point of the ordered closure. -/
theorem lift_commuting {A B : Sq n} (hAB : Commute A B) :
    ∃ φ : Coord n →ₐ[ℂ] ℂ, φ.mapMatrix (Xmat n) = A ∧ φ.mapMatrix (Ymat n) = B := by
  have hker : RingHom.ker (forget n).toRingHom ≤ RingHom.ker (entryEval A B).toRingHom := by
    intro P hP
    change forget n P = 0 at hP
    change entryEval A B P = 0
    apply vanishes_on_commuting (entryEval_curve P) _ hAB
    intro s
    change entryEval (x s) (y s) P = 0
    rw [← eval_forget, AlgHom.comp_apply, hP, map_zero]
  have : Algebra.FiniteType ℂ (Coord n) := (Coord n).fg_iff_finiteType.mp (coordFG n)
  obtain ⟨φ,hφ⟩ := lift_point (forget n) (forget_integral n) (entryEval A B) hker
  refine ⟨φ, ?_, ?_⟩
  · ext i j
    have h := hφ (MvPolynomial.X (.inl (i,j)))
    rw [forget, MvPolynomial.aeval_X, entryEval, MvPolynomial.aeval_X] at h
    exact h
  · ext i j
    have h := hφ (MvPolynomial.X (.inr (i,j)))
    rw [forget, MvPolynomial.aeval_X, entryEval, MvPolynomial.aeval_X] at h
    exact h

end IsoComm.Density
