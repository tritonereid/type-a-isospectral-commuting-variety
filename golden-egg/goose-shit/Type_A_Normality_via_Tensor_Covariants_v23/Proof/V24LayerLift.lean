import Proof.V24LayerFull
import Proof.V24ClosedActions

/-! # Restriction, uniqueness and the two obstructions on every layer

The four choices for source and target all give injective restriction
maps. For an isomorphism on the smaller open, extension is equivalent
to the vanishing of the two module-valued obstructions.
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

open Comparison

/-- The two complexes in Proposition 5.1. -/
abbrev Kind := Bool

abbrev Kind.covariants : Kind := false
abbrev Kind.transform : Kind := true

def object (n m : ℕ) : Kind → DerivedCategory.Plus (space n m).Modules
  | false => covPlus n m
  | true => transformPlus n m

abbrev term (n m r : ℕ) (k : Kind) := onStage r (object n m k)

lemma upper (n m : ℕ) (hr : 2 ≤ r) (k : Kind) :
    Closed.Upper (inc n m r) (term n m r k) r := by
  cases k
  · exact (equation8 n m hr).1
  · exact (equation8 n m hr).2.1

lemma lower (n m : ℕ) (hr : 2 ≤ r) (l : Kind) :
    Closed.Lower (inc n m r) (term n m r l) r := by
  cases l
  · exact (equation8 n m hr).2.2.1
  · exact (equation8 n m hr).2.2.2

lemma separated (n m : ℕ) (hr : 2 ≤ r) (k l : Kind) :
    Support.noSupportedMaps (Ringed.complement (inc n m r)) (term n m r k) (term n m r l) :=
  Closed.separated _ _ _ _ (upper n m hr k) (lower n m hr l)

theorem restrict_injective (n m : ℕ) (hr : 2 ≤ r) (k l : Kind) :
    Function.Injective (fun f : term n m r k ⟶ term n m r l =>
      (Support.onOpen (previous n m r)).map f) := by
  have h := separated n m hr k l
  rw [compl] at h
  exact Support.restriction_injective _ h

abbrev forgetLayer (n m r : ℕ) := Support.onOpen (Ringed.complement (inc n m r))
abbrev partialObject (n m r : ℕ) (k : Kind) := (forgetLayer n m r).obj (term n m r k)

variable {k l : Kind}

def obstruction (hr : 2 ≤ r) (v : partialObject n m r k ⟶ partialObject n m r l) :
    Closed.inDegree (inc n m r) (term n m r k) ((r:ℤ)-1) ⟶
      (Ringed.localCohomology (inc n m r) r).obj (term n m r l) :=
  Closed.obstruction _ (upper n m hr k) (lower n m hr l) v

theorem vanishing_iff (hr : 2 ≤ r) (v : partialObject n m r k ⟶ partialObject n m r l) :
    obstruction hr v = 0 ↔ ∃! u : term n m r k ⟶ term n m r l, (forgetLayer n m r).map u = v := by
  rw [obstruction,Closed.obstruction_zero]
  exact ⟨fun ⟨u,hu⟩ => ⟨u,hu,fun _ h => Support.restriction_injective _ (separated _ _ hr k l)
    (h.trans hu.symm)⟩, ExistsUnique.exists⟩

theorem extension_iff (hr : 2 ≤ r) (v : partialObject n m r k ≅ partialObject n m r l) :
    obstruction hr v.hom = 0 ∧ obstruction hr v.inv = 0 ↔
      ∃! u : term n m r k ≅ term n m r l, (forgetLayer n m r).mapIso u = v := by
  rw [obstruction,obstruction,Closed.obstruction_zero,Closed.obstruction_zero]
  constructor
  · rintro ⟨h,h'⟩
    exact Support.extend_iso _ v (separated _ _ hr k k) (separated _ _ hr l l)
      (separated _ _ hr k l) ((Support.extends_iff _ _).mp h) ((Support.extends_iff _ _).mp h')
  · rintro ⟨u,hu,-⟩
    exact ⟨⟨u.hom,congrArg Iso.hom hu⟩,⟨u.inv,congrArg Iso.inv hu⟩⟩

theorem lift_intertwines (hr : 2 ≤ r) (f : term n m r k ⟶ term n m r l)
    (a : term n m r k ⟶ term n m r k) (b : term n m r l ⟶ term n m r l)
    (h : (forgetLayer n m r).map a ≫ (forgetLayer n m r).map f =
      (forgetLayer n m r).map f ≫ (forgetLayer n m r).map b) :
    a ≫ f = f ≫ b := Support.extend_commutes _ (separated _ _ hr k l) _ _ _ h

end IsoComm.V23.Layers
