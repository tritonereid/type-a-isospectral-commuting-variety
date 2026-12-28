import Proof.EquationMain
import Proof.Flag

/-!
# The equations in v19, Definition 1.1

The inner polynomial variable is t, the outer one is λ. Take all the
coefficients, before passing to the reduced scheme.  We compare to the
homogeneous pencil without dividing by a parameter or excluding repeated
eigenvalues.  The proof uses triangularisation and uniqueness of a multiset
of linear factors in ℂ[t][λ].
-/

noncomputable section
namespace IsoComm.V19
open Polynomial Points Density

variable {n : ℕ}

/-- The ordered linear factor parameter a + t b. -/
def line {R : Type*} [CommRing R] (a b : R) : R[X] := C a + X * C b

def charT {R : Type*} [CommRing R] (z : Ambient n → R) : R[X][X] :=
  (Matrix.of fun i j => line (matA z i j) (matB z i j)).charpoly

def factors {R : Type*} [CommRing R] (a b : Fin n → R) : R[X][X] :=
  ∏ i, (X - C (line (a i) (b i)))

def pencilT {R : Type*} [CommRing R] (z : Ambient n → R) : R[X][X] :=
  charT z - factors (eig1 z) (eig2 z)

/-- Definition 1.1, using the coefficients of one bivariate equation. -/
def gl (n : ℕ) : Set (Polys n) :=
  {P | (∃ i j, P = commutator (n := n) MvPolynomial.X i j) ∨
    (∃ k l, P = ((pencilT MvPolynomial.X).coeff k).coeff l)}

def sl (n : ℕ) : Set (Polys n) :=
  gl n ∪ {(matA MvPolynomial.X).trace, (matB MvPolynomial.X).trace}

variable (z : Ambient n → ℂ)

theorem mapT :
    Polynomial.map (mapRingHom (MvPolynomial.aeval (R := ℂ) z).toRingHom)
      (pencilT MvPolynomial.X) = pencilT z := by
  unfold pencilT charT factors
  rw [Polynomial.map_sub, ← Matrix.charpoly_map, Polynomial.map_prod]
  congr 1
  · congr 1
    ext i j : 1
    simp [line,matA,matB]
  apply Finset.prod_congr rfl
  intro i _
  simp [line,eig1,eig2]

theorem mapTcoeff (k l : ℕ) : MvPolynomial.aeval (R := ℂ) z
    (((pencilT MvPolynomial.X).coeff k).coeff l) = ((pencilT z).coeff k).coeff l := by
  rw [← mapT z, Polynomial.coeff_map]
  exact (Polynomial.coeff_map (p := (pencilT MvPolynomial.X).coeff k)
    (MvPolynomial.aeval (R := ℂ) z).toRingHom l).symm

lemma charT_eval (t : ℂ) : Polynomial.map (evalRingHom t) (charT z) =
    ((1 : ℂ) • matA z + t • matB z).charpoly := by
  rw [charT, ← Matrix.charpoly_map]
  congr 1
  ext i j : 1
  simp [line]
  exact mul_comm _ _

lemma factors_eval (a b : Fin n → ℂ) (t : ℂ) :
    Polynomial.map (evalRingHom t) (factors a b) =
      ∏ i : Fin n, (X - C (1 * a i + t * b i)) := by
  rw [factors,Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [line]
  exact mul_comm _ _

theorem charT_of_joint {a b : Fin n → ℂ}
    (h : JointSpectrum (matA z) (matB z) a b) : charT z = factors a b := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
  apply Polynomial.funext
  intro t
  have h' := (charT_eval z t).trans ((h 1 t).trans (factors_eval a b t).symm)
  have e := congrArg (fun P : ℂ[X] => P.coeff k) h'
  rw [coeff_map,coeff_map] at e
  exact e

private lemma split_roots (a b : Fin n → ℂ) :
    (factors a b).roots = Finset.univ.val.map (fun i => line (a i) (b i)) := by
  have h := Polynomial.roots_multiset_prod_X_sub_C
    (Finset.univ.val.map (fun i => line (a i) (b i)))
  rw [Multiset.map_map] at h
  exact h

private lemma recover (a b : Fin n → ℂ) (u v : ℂ) :
    ((factors a b).roots.map (fun P => X - C (u * P.coeff 0 + v * P.coeff 1))).prod =
      ∏ i, (X - C (u * a i + v * b i)) := by
  rw [split_roots,Multiset.map_map]
  have h (i : Fin n) :
      (line (a i) (b i)).coeff 0 = a i ∧ (line (a i) (b i)).coeff 1 = b i := by
    simp [line]
  simp only [Function.comp_def, fun i => (h i).1, fun i => (h i).2]
  rfl

theorem pencilT_iff (hc : Commute (matA z) (matB z)) :
    pencilT z = 0 ↔ JointSpectrum (matA z) (matB z) (eig1 z) (eig2 z) := by
  rw [pencilT,sub_eq_zero]
  refine ⟨fun he => ?_,charT_of_joint z⟩
  obtain ⟨g,hA,hB⟩ := simultaneous_triangular hc
  have hs := flag_spectrum g hA hB
  intro u v
  rw [hs u v,← recover _ _ u v, ← recover (eig1 z) (eig2 z) u v, ← he, charT_of_joint z hs]

lemma zeros_gl :
    (∀ P ∈ gl n, MvPolynomial.aeval z P = 0) ↔ ∀ P ∈ equations n, MvPolynomial.aeval z P = 0 := by
  rw [zeros_iff]
  constructor
  · intro h
    have hc : Commute (matA z) (matB z) := by
      apply sub_eq_zero.mp
      ext i j
      rw [← map_commutator]
      exact h _ (Or.inl ⟨i,j,rfl⟩)
    refine ⟨hc, (pencilT_iff z hc).mp ?_⟩
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k =>
      AddMonoidAlgebra.ext (Finsupp.ext fun l => ?_))
    change ((pencilT z).coeff k).coeff l = ((0 : ℂ[X][X]).coeff k).coeff l
    rw [← mapTcoeff, coeff_zero, coeff_zero]
    exact h _ (Or.inr ⟨k,l,rfl⟩)
  rintro ⟨hc,hs⟩ P (⟨i,j,rfl⟩|⟨k,l,rfl⟩)
  · rw [map_commutator,hc.eq,sub_self]
    rfl
  · rw [mapTcoeff,(pencilT_iff z hc).mpr hs,coeff_zero,coeff_zero]

lemma zeros_sl :
    (∀ P ∈ sl n, MvPolynomial.aeval z P = 0) ↔
    ∀ P ∈ slEquations n, MvPolynomial.aeval z P = 0 := by
  rw [sl,slEquations, Set.forall_mem_union, Set.forall_mem_union,zeros_gl]

open MvPolynomial in
theorem gl_radical (n : ℕ) :
    (Ideal.span (gl n)).radical = (Ideal.span (equations n)).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
      ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), zeroLocus_span, zeroLocus_span]
  congr 1
  exact Set.ext fun z => zeros_gl z

open MvPolynomial in
theorem sl_radical (n : ℕ) :
    (Ideal.span (sl n)).radical = (Ideal.span (slEquations n)).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
      ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), zeroLocus_span, zeroLocus_span]
  congr 1
  exact Set.ext fun z => zeros_sl z

/-- Normality and Hartogs extension for a quotient of the ambient polynomial ring. -/
def overIdeal (I : Ideal (Polys n)) : Prop :=
  NormalStalks (Polys n ⧸ I) ∧
    Extension (eig1 fun j => Ideal.Quotient.mk I (MvPolynomial.X j))
      (eig2 fun j => Ideal.Quotient.mk I (MvPolynomial.X j))

/-- Theorem 5.2, for the literal equations of Definition 1.1. The proof
also yields the corresponding extension statement on the traceless locus. -/
theorem theorem52 (n : ℕ) (hn : 0 < n) :
    locusMain (gl n) ∧ locusMain (sl n) := by
  change overIdeal (Ideal.span (gl n)).radical ∧ overIdeal (Ideal.span (sl n)).radical
  rw [gl_radical,sl_radical]
  exact theorem11_equations n hn

theorem theorem52_explicit (n : ℕ) (hn : 0 < n) :
    NormalStalks (reducedRing (gl n)) ∧ NormalStalks (reducedRing (sl n)) ∧
    Extension (eig1 (classes (gl n))) (eig2 (classes (gl n))) :=
  ⟨(theorem52 n hn).1.1,(theorem52 n hn).2.1,(theorem52 n hn).1.2⟩

end IsoComm.V19
