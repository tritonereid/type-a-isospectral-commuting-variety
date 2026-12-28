import Proof.V24LocTriangle

/-! # The extension obstruction used in Proposition 5.1

For an actual morphism on the open set, first take its adjoint.
Composition with the connecting map is the obstruction. Vanishing
is equivalent to extendability. If the preceding Hom group is zero,
restriction is injective.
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

abbrev onOpen := (restrictFunctor V.ι).rightDerivedFunctorPlus

abbrev transpose (v : (onOpen V).obj K ⟶ (onOpen V).obj L) :=
  DerivedCategory.Plus.ι.map ((adjunction V).homEquiv K ((onOpen V).obj L) v)

lemma transpose_restrict (u : K ⟶ L) :
    transpose V ((onOpen V).map u) =
      DerivedCategory.Plus.ι.map u ≫ restrictUnit V L := by
  have h : (adjunction V).homEquiv K ((onOpen V).obj L) ((onOpen V).map u) =
      u ≫ (towardsOpen V).app L := by
    rw [Adjunction.homEquiv_unit]
    exact ((adjunction V).unit.naturality u).symm
  rw [transpose,h,Functor.map_comp]

theorem obstruction (L : DerivedCategory.Plus X.Modules) :
    ∃ d : DerivedCategory.Plus.ι.obj ((returnOpen V).obj L) ⟶ (total (supported V) L)⟦(1 : ℤ)⟧,
      Triangle.mk (along V L) (restrictUnit V L) d ∈ distTriang _ ∧
      ∀ (K : DerivedCategory.Plus X.Modules) (v : (onOpen V).obj K ⟶ (onOpen V).obj L),
        (∃ u : K ⟶ L, (onOpen V).map u = v) ↔ transpose V v ≫ d = 0 := by
  obtain ⟨d,hd⟩ := localization V L
  refine ⟨d,hd,fun K v => ?_⟩
  rw [← extend_iff hd]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨DerivedCategory.Plus.ι.map u,(transpose_restrict V u).symm⟩
  · rintro ⟨u,hu⟩
    let w : K ⟶ L := ObjectProperty.homMk u
    refine ⟨w,((adjunction V).homEquiv K ((onOpen V).obj L)).injective
      (DerivedCategory.Plus.ι.map_injective ?_)⟩
    exact (transpose_restrict V w).trans hu

theorem restriction_injective
    (h : Subsingleton (DerivedCategory.Plus.ι.obj K ⟶ total (supported V) L)) :
    Function.Injective (fun u : K ⟶ L => (onOpen V).map u) := by
  intro u w hw
  apply DerivedCategory.Plus.ι.map_injective
  apply extend_unique (localization V L) h
  rw [← transpose_restrict, ← transpose_restrict]
  exact congrArg (transpose V) hw

end IsoComm.V23.Support
