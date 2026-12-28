import Proof.V24LayerCheck

/-! # The normalized comparison on all opens and both obstruction maps

The comparison on the ambient space has already been constructed by
the algebraic argument. Consequently the evaluation rule and extension
test can be imposed simultaneously, with no prescribed comparison or
operator identities as hypotheses.
-/

noncomputable section
namespace IsoComm.V23.Layers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open V19 V19.Cx V19.Stratum Parts
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 590000
set_option synthInstance.maxHeartbeats 82000
variable {n m r : ℕ}

open V19.Hyper V19.Hilb V19.Hilb.Glued V19.Hilb.External V19.Hilb.Compare Sheaves
open Scheme.Modules Support
open scoped TensorProduct

abbrev onPrevious (n m r : ℕ) := (forgetLayer n m r).mapIso (compare n m r)

theorem both_zero (n m : ℕ) (hr : 2 ≤ r) :
    obstruction hr (onPrevious n m r).hom = 0 ∧ obstruction hr (onPrevious n m r).inv = 0 :=
  obstruction_vanishes hr (compare n m r) _ rfl

theorem unique_comparison (n m : ℕ) :
    ∃! e : Layers.object n m .covariants ≅ Layers.object n m .transform,
      (onOpen (U n m 0)).mapIso e =
        (onOpen (U n m 0)).mapIso (Layers.comparison n m) :=
  ⟨Layers.comparison n m,rfl,fun _ h =>
    Iso.ext (distinct_injective _ _ .covariants .transform (congrArg Iso.hom h))⟩

abbrev covS (n : ℕ) (σ : Orderings m) :
    Layers.object n m .covariants ⟶ Layers.object n m .covariants :=
  ObjectProperty.homMk (operator (permute n σ).map)

abbrev covQ (p : R n m) :
    Layers.object n m .covariants ⟶ Layers.object n m .covariants :=
  ObjectProperty.homMk (operator (Cx.multiply p).map)

abbrev transformS (n : ℕ) (σ : Orderings m) :
    Layers.object n m .transform ⟶ Layers.object n m .transform :=
  ObjectProperty.homMk (geometricS n σ)

abbrev transformQ (p : R n m) :
    Layers.object n m .transform ⟶ Layers.object n m .transform :=
  ObjectProperty.homMk (geometricQ p)

theorem inputs (n m r : ℕ) :
    (∀ σ : Orderings m, (onOpen (U n m r)).map (covS n σ) ≫ (compare n m r).hom =
      (compare n m r).hom ≫ (onOpen (U n m r)).map (transformS n σ)) ∧
    (∀ p : R n m, (onOpen (U n m r)).map (covQ p) ≫ (compare n m r).hom =
      (compare n m r).hom ≫ (onOpen (U n m r)).map (transformQ p)) := by
  constructor
  · intro σ
    have h : covS n σ ≫ (Layers.comparison n m).hom =
        (Layers.comparison n m).hom ≫ transformS n σ :=
      DerivedCategory.Plus.ι.map_injective (geometricComparison_S n σ)
    have he := congrArg (onOpen (U n m r)).map h
    simp only [Functor.map_comp] at he
    exact he
  · intro p
    have h : covQ p ≫ (Layers.comparison n m).hom =
        (Layers.comparison n m).hom ≫ transformQ p :=
      DerivedCategory.Plus.ι.map_injective (geometricComparison_Q p)
    have he := congrArg (onOpen (U n m r)).map h
    simp only [Functor.map_comp] at he
    exact he

theorem normalized (n m : ℕ) :
    (∀ (A : Type*) [CommRing A] [Algebra (R n m) A] (h : Off n m A)
        (σ : Orderings m) (f : Orderings m → A),
      evalOrdering A h (geometricSpecialize A (DerivedCategory.Plus.ι.mapIso (Layers.comparison n m))
        (Compare.tensor A h (tensorLabel σ))) f = f σ) ∧
    ∀ (r : ℕ) (hr : 2 ≤ r),
      obstruction hr (onPrevious n m r).hom = 0 ∧
      obstruction hr (onPrevious n m r).inv = 0 ∧
      ∃! e : term n m r .covariants ≅ term n m r .transform,
        (forgetLayer n m r).mapIso e = onPrevious n m r :=
  ⟨fun A _ _ => geometricEvaluation A,fun _ hr => normalized_extension hr _ rfl⟩

end IsoComm.V23.Layers
