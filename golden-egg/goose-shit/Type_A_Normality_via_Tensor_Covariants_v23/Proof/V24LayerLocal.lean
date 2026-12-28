import Proof.V24RingedPoint
import Proof.V24ClosedHom

/-! # Locality of the support cohomology sheaves at a point -/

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

open Support
section
variable (V W D : Y.Opens) (L : DerivedCategory.Plus Y.Modules) (a : ℤ)

lemma agree (h : D.ι ⁻¹ᵁ V = D.ι ⁻¹ᵁ W) :
    Nonempty ((restrictFunctor D.ι).obj (supportedSheaf V L a) ≅
      (restrictFunctor D.ι).obj (supportedSheaf W L a)) := by
  obtain ⟨e⟩ := restriction D.ι V L a
  obtain ⟨u⟩ := restriction D.ι W L a
  rw [h] at e
  exact ⟨e ≪≫ u.symm⟩

theorem stalk_transfer (h : D.ι ⁻¹ᵁ V = D.ι ⁻¹ᵁ W) (y : Y) (hy : y ∈ D)
    (hz : IsZero ((linearStalk y).obj (supportedSheaf W L a))) :
    IsZero ((linearStalk y).obj (supportedSheaf V L a)) := by
  obtain ⟨e⟩ := agree V W D L a h
  let x : D.toScheme := ⟨y,hy⟩
  let u : (supportedSheaf V L a).presheaf.stalk y ≅
      (supportedSheaf W L a).presheaf.stalk y :=
    ((restrictStalkNatIso D.ι x).app _).symm ≪≫
      (IsoComm.V23.Upper.stalk (X:=D.toScheme.toTopCat) x).mapIso
        ((SheafOfModules.toSheaf D.toScheme.ringCatSheaf).mapIso e) ≪≫
      (restrictStalkNatIso D.ι x).app _
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (u.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr
      (ModuleCat.isZero_iff_subsingleton.mp hz))

end

lemma upper_iff (K : DerivedCategory.Plus Y.Modules) (r : ℤ) :
    Upper i K r ↔ ∀ a : ℤ, r ≤ a → ∀ y : Y, y ∈ Set.range i →
      IsZero ((linearStalk y).obj ((homologyFunctor _ a).obj K.obj)) := by
  unfold Upper
  refine forall_congr' (fun a => forall_congr' (fun _ => ?_))
  rw [Ringed.atPoint_zero_iff]
  constructor
  · rintro h _ ⟨x,rfl⟩
    exact (h x).of_iso (Ringed.pullAtPoint i x _).symm
  · intro h x
    exact (h (i x) ⟨x,rfl⟩).of_iso (Ringed.pullAtPoint i x _)

variable [IsClosedImmersion i]
lemma lower_iff (L : DerivedCategory.Plus Y.Modules) (r : ℤ) :
    Lower i L r ↔ ∀ a : ℤ, a < r → ∀ y : Y, y ∈ Set.range i →
      IsZero ((linearStalk y).obj (supportedSheaf (complement i) L a)) := by
  unfold Lower
  refine forall_congr' (fun a => forall_congr' (fun _ => ?_))
  rw [Ringed.localCohomology_zero_iff]
  exact ⟨fun h _ ⟨x,hx⟩ => hx ▸ h x,fun h x => h _ ⟨x,rfl⟩⟩

end IsoComm.V23.Closed
