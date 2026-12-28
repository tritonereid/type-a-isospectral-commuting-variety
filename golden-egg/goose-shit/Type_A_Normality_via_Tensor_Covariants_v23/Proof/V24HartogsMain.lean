import Proof.V24HartogsScheme
import Proof.V24HartogsGL

/-!
# Normal Hartogs extension and the ordered commuting locus

* `iInf_height_one` proves the intersection formula for arbitrary Noetherian
  normal domains.
* `affine` and `Normal.global` prove bijective restriction on actual regular
  sections in the affine and locally Noetherian scheme settings.
* `Normal.directImage` gives the canonical isomorphism on the entire structure
  presheaf. The two results below specialize it to the no-triple open.
* `gl_extension` and `theorem52` state the resulting global conclusions.
-/

noncomputable section
namespace IsoComm.V23.Hartogs

open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite Points

abbrev glSpec (n : ℕ) := Spec (CommRingCat.of (glRing n))

/-- The open of the ordered spectrum with no triple coincidence. -/
abbrev glOpen (n : ℕ) : (glSpec n).Opens :=
  noTripleOpen (eig1 (glCoordinates n)) (eig2 (glCoordinates n))

theorem gl_normal (n : ℕ) : Normal (glSpec n) :=
  normalStalks_iff.mpr (gl_closed n)

lemma gl_coheight (n : ℕ) (p : glSpec n) (hp : Order.coheight p < 2) : p ∈ glOpen n := by
  have he := idealHeight_eq_coheight (CommRingCat.of (glRing n)) p
  exact gl_low n p (he.trans_lt hp)

/-- For every open subset of the ordered commuting locus, deleting all
triple coincidences does not change its ring of regular functions. -/
theorem gl_restriction (n : ℕ) (W : (glSpec n).Opens) :
    Function.Bijective ((glSpec n).presheaf.map
      (homOfLE (show W ⊓ glOpen n ≤ W from inf_le_left)).op) :=
  (gl_normal n).restriction (glOpen n) (gl_coheight n) W

/-- The canonical structure map for the inclusion of the no-triple open
is an isomorphism on all sections simultaneously. -/
theorem gl_directImage (n : ℕ) : IsIso (glOpen n).ι.c := by
  apply (gl_normal n).directImage
  rw [Scheme.Opens.opensRange_ι]
  exact gl_coheight n

end IsoComm.V23.Hartogs
