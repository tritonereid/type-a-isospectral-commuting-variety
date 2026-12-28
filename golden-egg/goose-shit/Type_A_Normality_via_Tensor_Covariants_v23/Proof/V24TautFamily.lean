import Proof.V24TautChange
import Proof.V24TautInter
import Proof.V23GeometricIdeals
import Proof.V23GeometricOrdered
import Proof.V19DepthFamIncidence

/-!
# The simultaneous marked family on the Hilbert scheme with spectators

The summands are the actual universal incidence ideals on the base.
Taking their sum and descending the quotient modules defines the
scheme-theoretic simultaneous incidence family. Marking further points
is the canonical quotient morphism.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 300000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}
open AlgebraicGeometry CategoryTheory TensorProduct V19.Hilb.Glued V19.Hilb.Geometric
  V19.Hilb.Smooth V19.Hilb.Affine.Descent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def baseSum (S : Finset (Fin (count m n))) (D : Finset (Fin m)) : Ideal (A S) :=
  ⨆ i ∈ D, baseUniversal S i

lemma baseSum_mono (S : Finset (Fin (count m n))) (h : D ⊆ E) :
    baseSum S D ≤ baseSum S E :=
  iSup₂_le fun i hi => le_iSup₂_of_le i (h hi) le_rfl

lemma baseSum_map (hS : S.Nonempty) (h : S ⊆ T) (D : Finset (Fin m)) :
    (baseSum S D).map (inclBase h) = baseSum T D := by
  simp only [baseSum,Ideal.map_iSup,universal_map hS h]

lemma ordered_sum (hS : S.Nonempty) (D : Finset (Fin m)) :
    (baseSum S D).map (algebraMap (A S) (U S)) = incidence S D := by
  simp only [baseSum,Ideal.map_iSup,pull_universal hS,incidence_eq hS]

theorem test_formula (hS : S.Nonempty) (D : Finset (Fin m)) :
    baseSum S D = ⨆ i ∈ D, (Frame.Global.incidence n i).atTest
      (.of (A S)) (baseMap S hS) := by
  simp only [Frame.Global.incidence_chart]
  rfl

abbrev BaseFamily (S : Finset (Fin (count m n))) (D : Finset (Fin m)) :=
  A S ⧸ baseSum S D

def diagram (n : ℕ) (D : Finset (Fin m)) : Cartesian (bAtlas m n) where
  obj i := ModuleCat.of (A i.val) (BaseFamily i.val D)
  step := fun {i j} h => Q.jump (inclBase h) (baseSum_map i.property h D)
  refl i x := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  trans := by
    intro i j k h l x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  change := fun {i j} h => Q.cartesian (inclBase h) (baseSum_map i.property h D)

abbrev family (n : ℕ) (D : Finset (Fin m)) : (Glued.base m n).Modules :=
  (diagram n D).glue

abbrev orderedFamily (n : ℕ) (D : Finset (Fin m)) : (Glued.ordered m n).Modules :=
  orderedSheaf (diagram n D)

def diagramMap (n : ℕ) (h : D ⊆ E) :
    Cartesian.Morphism (diagram n D) (diagram n E) where
  app i := Q.enlarge (baseSum_mono i.val h)
  natural := by
    intro i j h x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

abbrev familyMap (n : ℕ) (h : D ⊆ E) : family n D ⟶ family n E :=
  (diagramMap n h).descend

abbrev orderedFamilyMap (n : ℕ) (h : D ⊆ E) : orderedFamily n D ⟶ orderedFamily n E :=
  onOrdered (diagramMap n h)

def baseRead (hS : S.Nonempty) (D : Finset (Fin m)) :
    BaseFamily S D ≃ₗ[A S] Hilb.Affine.Sec (baseMap S hS) (family n D) :=
  readBase (diagram n D) hS

def orderedRead (hS : S.Nonempty) (D : Finset (Fin m)) :
    (U S ⧸ incidence S D) ≃ₗ[U S] Hilb.Affine.Sec (orderedMap S hS) (orderedFamily n D) :=
  (Q.baseChange (ordered_sum hS D)).trans (readOrdered (diagram n D) hS)

end IsoComm.V23.Taut
