import Proof.V19Pencil

/-! # The reduced image closure in Definition 1.1 -/

noncomputable section
namespace IsoComm.V23
open Points Density
variable {n : ℕ}

def closedPoint (p : Point n) : PrimeSpectrum (Polys n) :=
  ⟨RingHom.ker (MvPolynomial.eval (entries p)), RingHom.ker_isPrime _⟩

/-- The parametrization by an invertible matrix and two diagonal matrices. -/
def param (p : Param n) : PrimeSpectrum (Polys n) := closedPoint (diagPoint p)

theorem param_coordinates (p : Param n) :
    let z := entries (diagPoint p)
    matA z = p.1.val * Matrix.diagonal p.2.1 * (p.1⁻¹).val ∧
    matB z = p.1.val * Matrix.diagonal p.2.2 * (p.1⁻¹).val ∧
    eig1 z = p.2.1 ∧ eig2 z = p.2.2 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem traceless_iff (p : Param n) :
    Traceless p ↔ (∑ i, p.2.1 i) = 0 ∧ (∑ i, p.2.2 i) = 0 := by
  rw [Traceless,trace_x_eq_sum,trace_y_eq_sum]

def glImage (n : ℕ) := Set.range (@param n)
def slImage (n : ℕ) := @param n '' {p : Param n | Traceless p}

def closureIdeal (S : Set (PrimeSpectrum (Polys n))) : Ideal (Polys n) :=
  PrimeSpectrum.vanishingIdeal (closure S)

theorem closure_support (S : Set (PrimeSpectrum (Polys n))) :
    PrimeSpectrum.zeroLocus (closureIdeal S : Set (Polys n)) = closure S := by
  rw [closureIdeal,PrimeSpectrum.vanishingIdeal_closure,
    PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]

theorem closure_reduced (S : Set (PrimeSpectrum (Polys n))) :
    (closureIdeal S).IsRadical := by
  have he : (closureIdeal S).radical = closureIdeal S := by
    rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,closure_support]
    rfl
  exact he.le

lemma represent (P : Polys n) :
    ∃ f : Coord n, ∀ p : Point n,
      atPoint p f = MvPolynomial.eval (entries p) P := by
  have h : evalMap (id : Point n → Point n) P ∈ (onFamily id).range := by
    rw [onFamily_range, ← evalMap_range]
    exact ⟨P,rfl⟩
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun p => (congrFun hf p).trans (evalMap_apply _ _ _)⟩

theorem closure_gl (n : ℕ) :
    closureIdeal (glImage n) = (Ideal.span (equations n)).radical := by
  rw [radical_equations,closureIdeal,PrimeSpectrum.vanishingIdeal_closure]
  ext P
  rw [PrimeSpectrum.mem_vanishingIdeal,mem_vanishingIdeal,glImage,Set.forall_mem_range]
  change (∀ p : Param n, MvPolynomial.eval (entries (diagPoint p)) P = 0) ↔
    ∀ p : Point n, MvPolynomial.eval (entries p) P = 0
  obtain ⟨f,hf⟩ := represent P
  refine ⟨fun h p => ?_,fun h p => h _⟩
  have he : f = 0 := Subtype.ext (funext fun t =>
    (atPoint_diag t f).symm.trans ((hf _).trans (h t)))
  rw [← hf,he,map_zero]

theorem closure_sl (n : ℕ) (hn : 0 < n) :
    closureIdeal (slImage n) = (Ideal.span (slEquations n)).radical := by
  rw [radical_slEquations,closureIdeal,PrimeSpectrum.vanishingIdeal_closure]
  ext P
  rw [PrimeSpectrum.mem_vanishingIdeal,mem_vanishingIdeal,slImage,Set.forall_mem_image]
  change (∀ p : Param n, Traceless p → MvPolynomial.eval (entries (diagPoint p)) P = 0) ↔
    ∀ p : SLPoint n, MvPolynomial.eval (entries p.val) P = 0
  obtain ⟨f,hf⟩ := represent P
  refine ⟨fun h p => ?_,fun h p hp => h ⟨diagPoint p,hp⟩⟩
  have he : slRestrict n f = 0 := Subtype.ext (funext fun t =>
    (atPoint_diag (center t) f).symm.trans ((hf _).trans (h _ (traceless_center hn _))))
  rw [← hf,← atPoint_centered p f,centered,AlgHom.comp_apply,he,map_zero,map_zero]

abbrev glRing (n : ℕ) := Polys n ⧸ closureIdeal (glImage n)
abbrev slRing (n : ℕ) := Polys n ⧸ closureIdeal (slImage n)

def glCoordinates (n : ℕ) (j : Ambient n) : glRing n :=
  Ideal.Quotient.mk _ (MvPolynomial.X j)
def slCoordinates (n : ℕ) (j : Ambient n) : slRing n :=
  Ideal.Quotient.mk _ (MvPolynomial.X j)

/-- Theorem 5.2. Both reduced image closures have normal local rings.
The restriction away from triple collisions is bijective in both cases. -/
theorem theorem52 (n : ℕ) (hn : 0 < n) :
    NormalStalks (glRing n) ∧ NormalStalks (slRing n) ∧
    Extension (eig1 (glCoordinates n)) (eig2 (glCoordinates n)) ∧
    Extension (eig1 (slCoordinates n)) (eig2 (slCoordinates n)) := by
  have h : V19.overIdeal (closureIdeal (glImage n)) ∧
      V19.overIdeal (closureIdeal (slImage n)) := by
    rw [closure_gl,closure_sl n hn]
    exact theorem11_equations n hn
  exact ⟨h.1.1,h.2.1,h.1.2,h.2.2⟩

end IsoComm.V23
