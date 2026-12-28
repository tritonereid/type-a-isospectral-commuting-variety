import Proof.Reduced
import Mathlib.RingTheory.Nullstellensatz

/-!
# Equations of the isospectral commuting locus

Use the entries of the commutator and every coefficient of the characteristic
pencil identity. The traceless locus adds the two trace equations. The
Nullstellensatz identifies the ideals of the full point sets with the radicals
of these explicit ideals. Thus the reduced coordinate rings have a presentation
which does not refer to a simultaneous eigenbasis.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Points

variable {n : ℕ}

abbrev Polys (n : ℕ) := MvPolynomial (Ambient n) ℂ

def matA {R : Type*} (z : Ambient n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => z (.inl (i,j))

def matB {R : Type*} (z : Ambient n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => z (.inr (.inl (i,j)))

def eig1 {R : Type*} (z : Ambient n → R) (i : Fin n) : R :=
  z (.inr (.inr (.inl i)))

def eig2 {R : Type*} (z : Ambient n → R) (i : Fin n) : R :=
  z (.inr (.inr (.inr i)))

/-- Difference between the characteristic polynomial of a pencil member
and the polynomial prescribed by the two ordered eigenvalue lists. -/
def pencil {R : Type*} [CommRing R] [Algebra ℂ R] (z : Ambient n → R) (u v : ℂ) :
    Polynomial R :=
  (u • matA z + v • matB z).charpoly -
    ∏ i : Fin n, (Polynomial.X - Polynomial.C (u • eig1 z i + v • eig2 z i))

def commutator {R : Type*} [CommRing R] (f : Ambient n → R) : Matrix (Fin n) (Fin n) R :=
  matA f * matB f - matB f * matA f

/-- Equations for commutation and the characteristic pencil. -/
def equations (n : ℕ) : Set (Polys n) :=
  {P | (∃ i j, P = commutator (n := n) X i j) ∨
       (∃ u v k, P = (pencil X u v).coeff k)}

/-- The traceless equations. -/
def slEquations (n : ℕ) : Set (Polys n) :=
  equations n ∪ {(matA X).trace, (matB X).trace}

variable (z : Ambient n → ℂ)

lemma map_matA : (aeval (R := ℂ) z).mapMatrix (matA X) = matA z := by
  ext i j
  exact aeval_X z _

lemma map_matB : (aeval (R := ℂ) z).mapMatrix (matB X) = matB z := by
  ext i j
  exact aeval_X z _

lemma map_commutator (i j : Fin n) :
    aeval (R := ℂ) z (commutator (n := n) X i j) =
    (matA z * matB z - matB z * matA z) i j := by
  change ((aeval (R := ℂ) z).mapMatrix (commutator X)) i j = _
  rw [commutator,map_sub,map_mul,map_mul,map_matA,map_matB]

lemma map_pencil (u v : ℂ) :
    Polynomial.map (aeval (R := ℂ) z).toRingHom (pencil X u v) = pencil z u v := by
  unfold pencil
  rw [Polynomial.map_sub,← Matrix.charpoly_map,Polynomial.map_prod]
  congr 1
  · change ((aeval (R := ℂ) z).mapMatrix (u • matA X + v • matB X)).charpoly = _
    rw [map_add,map_smul,map_smul,map_matA,map_matB]
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  simp [eig1,eig2]

lemma map_pencil_coeff (u v : ℂ) (k : ℕ) :
    aeval (R := ℂ) z ((pencil X u v).coeff k) = (pencil z u v).coeff k := by
  rw [← map_pencil z u v,Polynomial.coeff_map]
  rfl

lemma pencil_vanishes_iff :
    (∀ u v, pencil z u v = 0) ↔ JointSpectrum (matA z) (matB z) (eig1 z) (eig2 z) := by
  simp only [JointSpectrum,pencil,sub_eq_zero,smul_eq_mul]

lemma zeros_iff :
    (∀ P ∈ equations n, aeval z P = 0) ↔
      Commute (matA z) (matB z) ∧ JointSpectrum (matA z) (matB z) (eig1 z) (eig2 z) := by
  rw [← pencil_vanishes_iff]
  constructor
  · intro h
    constructor
    · apply sub_eq_zero.mp
      ext i j
      rw [← map_commutator]
      exact h _ (Or.inl ⟨i,j,rfl⟩)
    intro u v
    ext k : 2
    rw [← map_pencil_coeff]
    exact (h _ (Or.inr ⟨u,v,k,rfl⟩)).trans (Polynomial.coeff_zero k).symm
  rintro ⟨hc,hs⟩ P (⟨i,j,rfl⟩|⟨u,v,k,rfl⟩)
  · rw [map_commutator,hc.eq,sub_self]
    rfl
  · rw [map_pencil_coeff,hs,Polynomial.coeff_zero]

lemma slZeros_iff :
    (∀ P ∈ slEquations n, aeval z P = 0) ↔
      (Commute (matA z) (matB z) ∧ JointSpectrum (matA z) (matB z) (eig1 z) (eig2 z)) ∧
      (matA z).trace = 0 ∧ (matB z).trace = 0 := by
  rw [← zeros_iff]
  simp [slEquations,Matrix.trace,Matrix.diag,matA,matB]
  tauto

lemma entries_eta (hc : Commute (matA z) (matB z))
    (hs : JointSpectrum (matA z) (matB z) (eig1 z) (eig2 z)) :
    entries ⟨matA z,matB z,eig1 z,eig2 z,hc,hs⟩ = z := by
  funext i
  rcases i with (⟨i,j⟩|⟨i,j⟩|i|i) <;> rfl

theorem zeroLocus_equations (n : ℕ) :
    zeroLocus ℂ (Ideal.span (equations n)) = Set.range (@entries n) := by
  rw [zeroLocus_span]
  ext z
  rw [Set.mem_ofPred_eq,zeros_iff]
  constructor
  · rintro ⟨hc,hs⟩
    exact ⟨_,entries_eta z hc hs⟩
  rintro ⟨p,rfl⟩
  exact ⟨p.comm,p.spectrum⟩

theorem zeroLocus_slEquations (n : ℕ) :
    zeroLocus ℂ (Ideal.span (slEquations n)) =
      Set.range (entries ∘ (Subtype.val : SLPoint n → Point n)) := by
  rw [zeroLocus_span]
  ext z
  rw [Set.mem_ofPred_eq,slZeros_iff]
  constructor
  · rintro ⟨⟨hc,hs⟩,ht⟩
    exact ⟨⟨⟨matA z,matB z,eig1 z,eig2 z,hc,hs⟩,ht⟩,entries_eta z hc hs⟩
  rintro ⟨p,rfl⟩
  exact ⟨⟨p.val.comm,p.val.spectrum⟩,p.property⟩

lemma radical_eq_of_range {S : Type*} {q : S → Point n} (I : Ideal (Polys n))
    (h : zeroLocus ℂ I = Set.range (entries ∘ q)) :
    I.radical = Points.vanishingIdeal q := by
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),h]
  ext P
  rw [MvPolynomial.mem_vanishingIdeal_iff,mem_vanishingIdeal]
  simp [aeval_eq_eval]

theorem radical_equations (n : ℕ) :
    (Ideal.span (equations n)).radical = Points.vanishingIdeal (id : Point n → Point n) :=
  radical_eq_of_range _ (zeroLocus_equations n)

theorem radical_slEquations (n : ℕ) :
    (Ideal.span (slEquations n)).radical =
      Points.vanishingIdeal (Subtype.val : SLPoint n → Point n) :=
  radical_eq_of_range _ (zeroLocus_slEquations n)


/-- The reduced affine coordinate ring attached to a system of equations. -/
abbrev reducedRing (E : Set (Polys n)) := Polys n ⧸ (Ideal.span E).radical

/-- Ambient coordinates in the reduced quotient. -/
def classes (E : Set (Polys n)) (j : Ambient n) : reducedRing E :=
  Ideal.Quotient.mk _ (X j)

/-- For a family equal to the zero locus of the equations, the radical quotient
is exactly the ring of polynomial functions on that family. -/
def locusEquiv {S : Type*} (q : S → Point n) (E : Set (Polys n))
    (h : zeroLocus ℂ (Ideal.span E) = Set.range (entries ∘ q)) :
    reducedRing E ≃ₐ[ℂ] polynomialFunctions q :=
  (Ideal.quotientEquivAlgOfEq ℂ (radical_eq_of_range _ h)).trans (reducedEquiv q)

lemma locusEquiv_classes {S : Type*} (q : S → Point n) (E : Set (Polys n))
    (h : zeroLocus ℂ (Ideal.span E) = Set.range (entries ∘ q)) (j : Ambient n) (p : S) :
    (locusEquiv q E h (classes E j)).val p = entries (q p) j := by
  rw [locusEquiv,classes,AlgEquiv.trans_apply,Ideal.quotientEquivAlgOfEq_mk,reducedEquiv_mk,
    MvPolynomial.eval_X]

end IsoComm.Points
