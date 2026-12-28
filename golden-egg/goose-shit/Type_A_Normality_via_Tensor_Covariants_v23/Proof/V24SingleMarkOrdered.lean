import Proof.V24SingleMarkMultiplication
import Proof.V24SingleMarkQuotient
import Proof.V23GeometricSupported

/-!
# The short exact sequence on the correspondence

The kernel here is the geometric pullback of the tensor product with
a single active factor, computed by the universal ideal of that mark.
-/

noncomputable section
namespace IsoComm.V23.SingleMark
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

open IsoComm.V23.Taut

abbrev mark (i : Fin m) : (∅ : Finset (Fin m)) ⊆ {i} := Finset.empty_subset _

abbrev oneIdeal (n : ℕ) (i : Fin m) := productSheaf n {i}

abbrev oneInclude (n : ℕ) (i : Fin m) := multMap n {i}

abbrev oneRestrict (n : ℕ) (i : Fin m) := orderedFamilyMap n (mark i)

def chartRow (hS : S.Nonempty) (i : Fin m) :
    QuotientRow (B := U S)
      ((onChart (uAtlas m n) ⟨S,hS⟩).map (oneInclude n i))
      ((onChart (uAtlas m n) ⟨S,hS⟩).map (oneRestrict n i))
      (idealProduct S {i}) (incidence S ∅) (incidence S {i}) where
  bot := Taut.empty S
  same := by rw [Taut.single,idealProduct,Finset.prod_singleton]
  first := productRead hS {i}
  second := orderedRead hS ∅
  third := orderedRead hS {i}
  lift x := productRead_mul hS x
  restrict x := orderedRead_map hS (mark i) x

lemma one_zero (n : ℕ) (i : Fin m) : oneInclude n i ≫ oneRestrict n i = 0 := by
  apply zero_on_atlas (C := uAtlas m n)
  intro S hS
  rw [Functor.map_comp]
  exact (chartRow hS i).zero

abbrev source (n : ℕ) (i : Fin m) :=
  ShortComplex.mk (oneInclude n i) (oneRestrict n i) (one_zero n i)

theorem source_exact (n : ℕ) (i : Fin m) : (source n i).ShortExact := by
  have h₁ : (source n i).X₁.IsQuasicoherent := orderedSheaf_qc (idealDiagram n {i})
  have h₂ : (source n i).X₂.IsQuasicoherent := orderedSheaf_qc (diagram n (∅ : Finset (Fin m)))
  have h₃ : (source n i).X₃.IsQuasicoherent := orderedSheaf_qc (diagram n {i})
  exact from_sections (C := uAtlas m n) (source n i) fun j =>
    (chartRow j.property i).shortExact _


end IsoComm.V23.SingleMark
