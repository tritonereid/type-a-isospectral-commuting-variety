import Proof.V24LocExtension

/-! # Unique extension and compatibility with input operators

The two obstructions and the two diagonal Hom vanishing conditions
give an isomorphism. Vanishing for the mixed pair gives uniqueness
and compatibility with every operator whose restriction commutes.
-/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open V19.Cech.Direct DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 70000

variable {X : Scheme.{0}} (V : X.Opens)
  {K L : DerivedCategory.Plus X.Modules}

abbrev noSupportedMaps (K L : DerivedCategory.Plus X.Modules) :=
  Subsingleton (DerivedCategory.Plus.ι.obj K ⟶ total (supported V) L)

noncomputable def localizationBoundary (L : DerivedCategory.Plus X.Modules) :=
  Classical.choose (obstruction V L)

lemma boundary_distinguished :
    Triangle.mk (along V L) (restrictUnit V L) (localizationBoundary V L) ∈ distTriang _ :=
  (Classical.choose_spec (obstruction V L)).1

lemma extends_iff (v : (onOpen V).obj K ⟶ (onOpen V).obj L) :
    (∃ u : K ⟶ L, (onOpen V).map u = v) ↔ transpose V v ≫ localizationBoundary V L = 0 :=
  (Classical.choose_spec (obstruction V L)).2 K v

theorem extend_iso (v : (onOpen V).obj K ≅ (onOpen V).obj L)
    (hk : noSupportedMaps V K K) (hl : noSupportedMaps V L L)
    (hkl : noSupportedMaps V K L)
    (hf : transpose V v.hom ≫ localizationBoundary V L = 0)
    (hg : transpose V v.inv ≫ localizationBoundary V K = 0) :
    ∃! e : K ≅ L, (onOpen V).mapIso e = v := by
  obtain ⟨f,hf⟩ := (extends_iff V v.hom).mpr hf
  obtain ⟨g,hg⟩ := (extends_iff V v.inv).mpr hg
  have h : f ≫ g = 𝟙 K := by
    apply restriction_injective V hk
    dsimp only
    rw [Functor.map_comp,hf,hg,v.hom_inv_id,CategoryTheory.Functor.map_id]
  have h' : g ≫ f = 𝟙 L := by
    apply restriction_injective V hl
    dsimp only
    rw [Functor.map_comp,hg,hf,v.inv_hom_id,CategoryTheory.Functor.map_id]
  refine ⟨⟨f,g,h,h'⟩, Iso.ext hf,fun e he => ?_⟩
  apply Iso.ext
  exact restriction_injective V hkl ((congrArg Iso.hom he).trans hf.symm)

theorem extend_commutes (h : noSupportedMaps V K L) (f : K ⟶ L)
    (a : K ⟶ K) (b : L ⟶ L)
    (h' : (onOpen V).map a ≫ (onOpen V).map f = (onOpen V).map f ≫ (onOpen V).map b) :
    a ≫ f = f ≫ b := by
  apply restriction_injective V h
  simpa only [Functor.map_comp] using h'

end IsoComm.V23.Support
