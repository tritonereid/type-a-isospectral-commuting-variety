import Proof.V24ClosedDerived
import Proof.V24HomShift

/-! # The two Hom groups in Proposition 5.1

The first one vanishes by adjunction and the two bounds. The second
one is the obstruction group. Its additive equivalence with a Hom group
of modules over the inverse image ring is induced by adjunction,
cohomology and the standard shift isomorphism.
-/

noncomputable section
namespace IsoComm.V23.Closed
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open Ringed DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 78000
variable {Y Z : Scheme.{0}} (i : Z ⟶ Y)

variable [IsClosedImmersion i]
variable (K L : DerivedCategory.Plus Y.Modules)

abbrev source := ((inverseD i).obj K).obj

abbrev target := ((Ringed.derived i).obj L).obj

abbrev inDegree (a : ℤ) :=
  (Ringed.pull i).obj ((homologyFunctor _ a).obj K.obj)

def sourceIso (a : ℤ) :
    (homologyFunctor _ a).obj (source i K) ≅ inDegree i K a :=
  (exactCohomology (Ringed.pull i) a).app K

def homSupported :
    (K.obj ⟶ Support.total (Support.supported (complement i)) L) ≃+
      (source i K ⟶ target i L) :=
  (Edge.change (Iso.refl K.obj) (asDirect i L)).trans
    (Edge.adjoint (adjD i) K ((Ringed.derived i).obj L))

def homShifted :
    (K.obj ⟶ (Support.total (Support.supported (complement i)) L)⟦(1 : ℤ)⟧) ≃+
      (source i K ⟶ (target i L)⟦(1 : ℤ)⟧) :=
  (Edge.change (Iso.refl K.obj) ((shiftFunctor _ (1 : ℤ)).mapIso (asDirect i L))).trans
    (Edge.adjointShift (adjD i) K ((Ringed.derived i).obj L) 1)

variable (r : ℤ)

def Upper : Prop := ∀ a : ℤ, r ≤ a → IsZero (inDegree i K a)

def Lower : Prop := ∀ a : ℤ, a < r → IsZero ((localCohomology i a).obj L)

omit [IsClosedImmersion i] in
lemma upper (h : Upper i K r) : (source i K).IsLE (r-1) :=
  (isLE_iff _ _).mpr fun a ha => (h a (by omega)).of_iso (sourceIso i K a)

lemma lower (h : Lower i L r) : (target i L).IsGE r := (isGE_iff _ _).mpr h

theorem separated (hK : Upper i K r) (hL : Lower i L r) :
    Support.noSupportedMaps (complement i) K L := by
  have := upper i K r hK
  have := lower i L r hL
  have hs : Subsingleton (source i K ⟶ target i L) :=
    subsingleton_of_forall_eq 0 (fun u => TStructure.t.zero u (r-1) r (by omega))
  exact (homSupported i K L).toEquiv.subsingleton

def obstructionGroup (hK : Upper i K r) (hL : Lower i L r) :
    (K.obj ⟶ (Support.total (Support.supported (complement i)) L)⟦(1 : ℤ)⟧) ≃+
      (inDegree i K (r-1) ⟶ (localCohomology i r).obj L) :=
  have := upper i K r hK
  have := lower i L r hL
  (homShifted i K L).trans ((Edge.shiftedCohomology (source i K) (target i L) r).trans
    (Edge.change (sourceIso i K (r-1)) (Iso.refl _)))

end IsoComm.V23.Closed
