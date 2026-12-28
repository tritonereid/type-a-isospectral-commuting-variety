import Proof.V23Flat
import Proof.V23Zero
import Proof.V23Compare
import Proof.V19CovCoherent

/-!
# The second McKay comparison in Lemma 3.6

Both positive cohomologies in degree i are supported on strata of rank
at least i + 2. This gives vanishing of the two successive obstruction
groups. The unique lift extends the explicit comparison on the ideal
of the union of the mixed diagonals.
-/

noncomputable section
namespace IsoComm.V23.Symmetric
open V19 V19.Hilb V19.Hilb.Incidence V19.Cx V19.Hyper
open CategoryTheory DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
variable {n m : ℕ} [NeZero n]

lemma pp : ExtConditions (image (P n m)) (image (P n m)) := by
  intro i hi a ha
  exact Edge.poly_lower (H (P n m) i) (Edge.poly_support i hi) a (by omega)

omit [NeZero n] in
lemma pg : ExtConditions (image (P n m)) (image (G n m)) := by
  intro i hi a ha
  exact lowerG (H (P n m) i) (Edge.poly_support i hi) a (by omega)

lemma gp : ExtConditions (image (G n m)) (image (P n m)) := by
  intro i hi a ha
  exact Edge.poly_lower (H (G n m) i) (supportG i hi) a (by omega)

omit [NeZero n] in
lemma gg : ExtConditions (image (G n m)) (image (G n m)) := by
  intro i hi a ha
  exact lowerG (H (G n m) i) (supportG i hi) a (by omega)

theorem comparison (n m : ℕ) [NeZero n] :
    ∃ E : image (P n m) ≅ image (G n m),
      (homologyFunctor _ 0).map E.hom = (degreeZero n m).hom := by
  have : (image (P n m)).IsLE m := le_cube (polyCube n m)
  have := leG n m
  exact V23.compare m (count m n) pp pg gp gg (degreeZero n m)

def iso (n m : ℕ) [NeZero n] : image (P n m) ≅ image (G n m) :=
  (comparison n m).choose

theorem iso_zero (n m : ℕ) [NeZero n] :
    (homologyFunctor _ 0).map (iso n m).hom = (degreeZero n m).hom :=
  (comparison n m).choose_spec

theorem iso_value (p : unionIdeal n m) (E : Cell (count m n) 1) :
    read ((homologyFunctor _ 0).map (iso n m).hom (initial p)) E =
      embed m n (exchange n m p.val) := by
  rw [iso_zero]
  exact read_value p E

def fromFixed (n m : ℕ) [NeZero n] :
    image (fixedCube n m).complex ≅ image (G n m) :=
  (imageFunctor _).mapIso (invariantPolyIso n m) ≪≫ iso n m

theorem coherent (n m : ℕ) [NeZero n] : BoundedCoherent (image (G n m)) m :=
  (poly_coherent n m).transfer (iso n m)

end IsoComm.V23.Symmetric
