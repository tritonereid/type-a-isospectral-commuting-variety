import Proof.V23GeometricSections
import Proof.V23BasisIso

/-!
# Detecting sheaf isomorphisms on the affine atlas

A map of sheaves is invertible if its restrictions to an open affine
cover are invertible. For maps from a quasi-coherent module to the
direct image of an affine module, it suffices to compare values on any
larger affine chart.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Affine.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
open Scheme.Modules Glued
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000

variable {d : ℕ} {C : Atlas d} {X Y : Scheme.{0}} {R S : CommRingCat.{0}}

lemma check_iso {M N : X.Modules} (f : M ⟶ N) {I : Type}
    {Y : I → Scheme.{0}} (a : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (a i)]
    (hc : ∀ x : X, ∃ i, x ∈ Set.range (a i))
    (h : ∀ i, IsIso ((restrictFunctor (a i)).map f)) :
    IsIso f := by
  let B : Set X.Opens := {U | ∃ i, U ≤ (a i).opensRange}
  have hb : Opens.IsBasis B := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro U x hx
    obtain ⟨i,hi⟩ := hc x
    exact ⟨U ⊓ (a i).opensRange,⟨i,inf_le_right⟩,⟨hx,hi⟩,inf_le_left⟩
  have he : ∀ U ∈ B, IsIso (f.app U) := by
    rintro U ⟨i,hi⟩
    have ha : (a i) ''ᵁ ((a i) ⁻¹ᵁ U) = U :=
      ((a i).image_preimage_eq_opensRange_inf _).trans (inf_eq_right.mpr hi)
    rw [← ha]
    exact Scheme.Modules.Hom.isIso_iff_isIso_app.mp (h i) _
  let F := SheafOfModules.toSheaf.{0} X.ringCatSheaf
  rw [← isIso_iff_of_reflects_iso _ F]
  rw [TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
  intro x
  exact IsoComm.V23.Affine.basis_stalk hb f.mapPresheaf he x

lemma check_atlas {M N : C.scheme.Modules} (f : M ⟶ N)
    (h : ∀ i, IsIso ((restrictFunctor (Cartesian.chart C i)).map f)) : IsIso f := by
  apply check_iso f (Y:=fun i : Patch d => Spec (C.B i.val)) (Cartesian.chart C) _ h
  intro x
  obtain ⟨I,hI,hx⟩ := C.chart_cover x
  exact ⟨⟨I,hI⟩,hx⟩

lemma affine_ext {M N : (Spec R).Modules} [M.IsQuasicoherent] {f g : M ⟶ N}
    (h : ∀ x : Γ(M,⊤), f.app ⊤ x = g.app ⊤ x) : f = g := by
  apply (cancel_epi M.fromTildeΓ).mp
  apply tilde_ext
  intro x
  exact h _

lemma direct_ext_on {M : X.Modules} [M.IsQuasicoherent] (a : Spec R ⟶ X)
    [IsOpenImmersion a] {N : (Spec R).Modules}
    {f g : M ⟶ (pushforward a).obj N}
    (h : ∀ x : Sec a M, f.app (a ''ᵁ ⊤) x = g.app (a ''ᵁ ⊤) x) : f = g := by
  apply ((restrictAdjunction a).homEquiv M N).symm.injective
  apply affine_ext
  intro x
  rw [Adjunction.homEquiv_counit,Adjunction.homEquiv_counit,Hom.comp_app,Hom.comp_app,
    ConcreteCategory.comp_apply,ConcreteCategory.comp_apply]
  exact congrArg (((restrictAdjunction a).counit.app N).app ⊤) (h x)

lemma direct_ext_above {M : X.Modules} [M.IsQuasicoherent]
    {a : Spec R ⟶ X} [IsOpenImmersion a] {b : Spec S ⟶ X} {r : R ⟶ S}
    (w : Spec.map r ≫ a = b) {V : ModuleCat S} {f g : M ⟶ direct b V}
    (h : ∀ x : Sec a M, f.app (a ''ᵁ ⊤) x = g.app (a ''ᵁ ⊤) x) : f = g := by
  apply (cancel_mono (pushId w V).inv).mp
  apply direct_ext_on a
  intro x
  rw [Hom.comp_app,Hom.comp_app,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,h]

end IsoComm.V19.Hilb.Affine.Descent
