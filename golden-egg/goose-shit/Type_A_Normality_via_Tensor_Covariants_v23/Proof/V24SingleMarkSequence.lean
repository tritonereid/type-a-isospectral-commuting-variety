import Proof.V24SingleMarkInactive
import Proof.V24SingleMarkLayer

/-!
# Universal ideal sequence and the unit restriction on the two layers

The single-factor inclusion and the quotient map are written here
with the literal structure module on the ordered correspondence.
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

open DerivedCategory CategoryTheory.Pretriangulated
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 530000


open Scheme.Modules

abbrev quotientMap (n : ℕ) (i : Fin m) :
    structureModule (Glued.ordered m n) ⟶ orderedFamily n {i} :=
  (structureIso n m).hom ≫ oneRestrict n i

lemma inclusion_quotient (n : ℕ) (i : Fin m) :
    includeIntoRing n {i} ≫ quotientMap n i = 0 := by
  rw [includeIntoRing,quotientMap,Category.assoc,Iso.inv_hom_id_assoc]
  exact one_zero n i

abbrev universalRow (n : ℕ) (i : Fin m) :=
  ShortComplex.mk (includeIntoRing n {i}) (quotientMap n i) (inclusion_quotient n i)

theorem universal_exact (n : ℕ) (i : Fin m) : (universalRow n i).ShortExact := by
  refine ShortComplex.shortExact_of_iso (S₁ := source n i) ?_ (source_exact n i)
  refine ShortComplex.isoMk (Iso.refl _) (structureIso n m).symm (Iso.refl _) ?_ ?_
  · exact Category.id_comp _
  · exact (Iso.inv_hom_id_assoc (structureIso n m) _).trans (Category.comp_id _).symm

lemma first_inactive (r n : ℕ) {i j : Fin m} (h : j ≠ i) :
    IsIso ((restrictFunctor (pr₂ m n ⁻¹ᵁ firstLayer n r i).ι).map (includeIntoRing n {j})) := by
  rw [includeIntoRing,Functor.map_comp]
  have h₀ : ({j} : Finset (Fin m)) ⊆ ({i} : Finset (Fin m))ᶜ := by simpa using h.symm
  have := on_open (pr₂ m n ⁻¹ᵁ firstLayer n r i) (multMap n {j}) fun x hx =>
    mult_at_stalk h₀ x (show pr₂ m n x ∈ firstLayer n r i from hx).2
  infer_instance

lemma second_inactive (r n : ℕ) {i j : Fin m} (h : j ≠ i) :
    IsIso ((restrictFunctor (projection n m ⁻¹ᵁ secondLayer n r i).ι).map
      (includeIntoRing n {j})) :=
  inactive (by simpa using h.symm) (D := {i}) inf_le_right

def first_unit (r n : ℕ) {i j : Fin m} (h : j ≠ i) :
    (oneIdeal n j).restrict (pr₂ m n ⁻¹ᵁ firstLayer n r i).ι ≅
      structureModule (pr₂ m n ⁻¹ᵁ firstLayer n r i).toScheme :=
  have := first_inactive r n h
  asIso ((restrictFunctor (pr₂ m n ⁻¹ᵁ firstLayer n r i).ι).map (includeIntoRing n {j})) ≪≫
    restrictUnitIso _

def second_unit (r n : ℕ) {i j : Fin m} (h : j ≠ i) :
    (oneIdeal n j).restrict (projection n m ⁻¹ᵁ secondLayer n r i).ι ≅
      structureModule (projection n m ⁻¹ᵁ secondLayer n r i).toScheme :=
  have := second_inactive r n h
  asIso ((restrictFunctor (projection n m ⁻¹ᵁ secondLayer n r i).ι).map (includeIntoRing n {j})) ≪≫
    restrictUnitIso _


end IsoComm.V23.SingleMark
