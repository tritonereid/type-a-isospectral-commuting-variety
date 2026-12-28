import Proof.V24HartogsSLHeight
import Proof.V24DirectHartogs

/-!
# Normality and Hartogs extension on both ordered commuting spaces

The direct normality proof on the general linear space also gives
normality in the trace-zero case. The projection to the trace-zero space
preserves the triple conditions and admits height-preserving lifts.
In particular, on either space the structure sheaf is the direct image
of its restriction to the no-triple open.
-/

noncomputable section
namespace IsoComm.V23.Hartogs
open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite Points

theorem sl_height_one (n : ℕ) (hn : 0 < n) (p : PrimeSpectrum (slRing n))
    (hp : p.asIdeal.height < 2) : p ∈ slOpen n :=
  sl_height_of_gl hn (DirectProof.height_one n) p hp

theorem sl_bad_height (n : ℕ) (hn : 0 < n) (p : Ideal (slRing n)) [p.IsPrime]
    (hp : ¬ noTriple (eig1 (slCoordinates n)) (eig2 (slCoordinates n)) p) :
    2 ≤ p.height :=
  le_of_not_gt fun h => hp (sl_height_one n hn ⟨p, inferInstance⟩ h)

lemma sl_coheight (n : ℕ) (hn : 0 < n) (p : slSpec n) (hp : Order.coheight p < 2) :
    p ∈ slOpen n :=
  sl_height_one n hn p ((idealHeight_eq_coheight (CommRingCat.of (slRing n)) p).trans_lt hp)

theorem sl_normal (n : ℕ) (hn : 0 < n) : Normal (slSpec n) :=
  (DirectProof.theorem52 n hn).2.1

theorem sl_closed (n : ℕ) (hn : 0 < n) : IsIntegrallyClosed (slRing n) := by
  have := Scalars.sl_domain hn
  exact normalStalks_iff.mp (DirectProof.theorem52 n hn).2.1

theorem sl_fractions (n : ℕ) (hn : 0 < n) {K : Type*} [Field K] [Algebra (slRing n) K]
    [IsFractionRing (slRing n) K] {f : K}
    (hf : RegularOn (noTriple (eig1 (slCoordinates n)) (eig2 (slCoordinates n))) f) :
    ∃! r : slRing n, algebraMap (slRing n) K r = f := by
  have := Scalars.sl_domain hn
  have := sl_closed n hn
  apply extend_fraction _ hf
  intro P hP he
  apply sl_height_one n hn ⟨P, hP⟩
  change P.height < 2
  rw [he]
  exact_mod_cast (show (1 : ℕ) < 2 by decide)

theorem sl_restriction (n : ℕ) (hn : 0 < n) (W : (slSpec n).Opens) :
    Function.Bijective ((slSpec n).presheaf.map
      (homOfLE (show W ⊓ slOpen n ≤ W from inf_le_left)).op) :=
  (sl_normal n hn).restriction (slOpen n) (sl_coheight n hn) W

theorem sl_directImage (n : ℕ) (hn : 0 < n) : IsIso (slOpen n).ι.c := by
  apply (sl_normal n hn).directImage
  rw [Scheme.Opens.opensRange_ι]
  exact sl_coheight n hn

theorem sl_extension (n : ℕ) (hn : 0 < n) :
    Extension (eig1 (slCoordinates n)) (eig2 (slCoordinates n)) :=
  (sl_normal n hn).global (slOpen n) (sl_coheight n hn)

/-- Normality and unique extension on both affine closures. -/
theorem theorem52_full (n : ℕ) (hn : 0 < n) :
    NormalStalks (glRing n) ∧ NormalStalks (slRing n) ∧
    Extension (eig1 (glCoordinates n)) (eig2 (glCoordinates n)) ∧
    Extension (eig1 (slCoordinates n)) (eig2 (slCoordinates n)) := by
  obtain ⟨hgl, hsl, he⟩ := DirectProof.theorem52 n hn
  exact ⟨hgl, hsl, he, sl_extension n hn⟩

/-- The direct proof also gives the two sheaf isomorphisms at once. -/
theorem theorem52_sheaves (n : ℕ) (hn : 0 < n) :
    Normal (glSpec n) ∧ Normal (slSpec n) ∧
    IsIso (glOpen n).ι.c ∧ IsIso (slOpen n).ι.c := by
  have h : Normal (glSpec n) := (DirectProof.theorem52 n hn).1
  refine ⟨h, sl_normal n hn, h.directImage _ ?_, sl_directImage n hn⟩
  rw [Scheme.Opens.opensRange_ι]
  intro p hp
  exact DirectProof.height_one n p
    ((idealHeight_eq_coheight (CommRingCat.of (glRing n)) p).trans_lt hp)

end IsoComm.V23.Hartogs
