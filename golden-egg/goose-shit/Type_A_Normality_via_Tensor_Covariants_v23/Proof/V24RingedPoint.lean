import Proof.V24RingedRead

/-!
# Natural inverse image stalk formula over scheme local rings

For an arbitrary scheme morphism, taking the module inverse image and
then a stalk recovers the original module stalk over the original local
ring. On closed supports this computes the actual derived sheaf stalk.
-/

noncomputable section
namespace IsoComm.V23.Ringed
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 115000
open TopCat
variable {X Y : Scheme.{0}} (p : X ⟶ Y) (x : X)

def pullAtPoint (M : Y.Modules) :
    (atPoint p x).obj ((pull p).obj M) ≅ (Support.linearStalk (p x)).obj M := by
  let e := (pullStalk p.base (under (R:=Y.ringCatSheaf) M) x).symm
  refine ModuleCat.isoMk e ?_
  intro r
  ext s
  let t := (localRingEquiv p x).symm r
  have h := (inverseStalk_smul p.base (R:=Y.ringCatSheaf) M x t s).trans
    (ordinary_smul (p x) M _ _)
  change (pullStalk p.base (under (R:=Y.ringCatSheaf) M) x).inv _ =
    (localRingEquiv p x t) •
      (show (Support.linearStalk (p x)).obj M from e.hom s) at h
  rw [show localRingEquiv p x t = r from (localRingEquiv p x).apply_symm_apply r] at h
  exact h.symm

def pullAtPointIso :
    pull p ⋙ atPoint p x ≅ Support.linearStalk (p x) :=
  NatIso.ofComponents (pullAtPoint p x) (fun {M N} a => by
    ext s
    exact moduleStalk_natural p.base (R:=Y.ringCatSheaf) M x a s)

theorem atPoint_zero_iff (M : Modules p) :
    IsZero M ↔ ∀ x : X, IsZero ((atPoint p x).obj M) := by
  rw [underlying_zero_iff, TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  apply forall_congr'
  intro y
  rw [AddCommGrpCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  rfl

variable [IsClosedImmersion p]

def localCohomologyStalk (a : ℤ) :
    localCohomology p a ⋙ atPoint p x ≅
      (Support.supported (complement p)).rightDerivedFunctorPlus ⋙
        cohomology Y.Modules a ⋙ Support.linearStalk (p x) :=
  Functor.isoWhiskerRight (comparison p (complement p) a) (atPoint p x) ≪≫
    Functor.isoWhiskerLeft (Support.supported (complement p)).rightDerivedFunctorPlus
      (Functor.isoWhiskerLeft (cohomology Y.Modules a) (pullAtPointIso p x))

theorem localCohomology_zero_iff (Z : DerivedCategory.Plus Y.Modules) (a : ℤ) :
    IsZero ((localCohomology p a).obj Z) ↔ ∀ y : X,
      IsZero ((Support.linearStalk (p y)).obj (Support.supportedSheaf (complement p) Z a)) := by
  rw [atPoint_zero_iff]
  apply forall_congr'
  intro y
  exact ⟨fun h => h.of_iso ((localCohomologyStalk p y a).app Z).symm,
    fun h => h.of_iso ((localCohomologyStalk p y a).app Z)⟩

end IsoComm.V23.Ringed
