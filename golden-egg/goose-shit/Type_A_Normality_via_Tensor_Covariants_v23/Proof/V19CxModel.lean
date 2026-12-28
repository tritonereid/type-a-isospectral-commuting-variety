import Proof.V19Cech

/-!
# A Čech complex with explicit tensor factors on each intersection
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open Cx Cech CategoryTheory
open scoped Classical

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {t : ℕ}
  {X : Cover A M t} {S T : Finset (Fin t)}


structure Model (X : Cover A M t) where
  obj : Finset (Fin t) → ModuleCat.{0} A
  iso : ∀ {S : Finset (Fin t)}, S.Nonempty → obj S ≃ₗ[A] X.sec S
  res : ∀ {S T : Finset (Fin t)}, S.Nonempty → S ⊆ T → obj S →ₗ[A] obj T
  natural : ∀ {S T : Finset (Fin t)} (hS : S.Nonempty) (h : S ⊆ T) (w : obj S),
    (iso (hS.mono h) (res hS h w)).val = (iso hS w).val

namespace Model
variable (Y : Model X)

/-- Nonempty chart intersections use the indicated modules. At the empty
index this type is a subsingleton, so the cover is unaugmented. -/
abbrev part (S : Finset (Fin t)) := PLift S.Nonempty → Y.obj S

def step (h : S ⊆ T) : Y.part S →ₗ[A] Y.part T :=
  if hS : S.Nonempty then
    LinearMap.pi fun _ => (Y.res hS h).comp (LinearMap.proj ⟨hS⟩)
  else 0

lemma step_apply (hS : S.Nonempty) (h : S ⊆ T) (w : Y.part S) (hT : T.Nonempty) :
    Y.step h w ⟨hT⟩ = Y.res hS h (w ⟨hS⟩) := by
  rw [step,dite_eq_left hS]
  rfl

def read (S : Finset (Fin t)) : Y.part S →ₗ[A] X.part S :=
  if hS : S.Nonempty then
    (LinearEquiv.ofEq (X.sec S) (X.part S) (X.part_eq hS).symm).toLinearMap.comp
      ((Y.iso hS).toLinearMap.comp (LinearMap.proj ⟨hS⟩))
  else 0

lemma read_apply (hS : S.Nonempty) (w : Y.part S) :
    (Y.read S w).val = (Y.iso hS (w ⟨hS⟩)).val := by
  rw [read,dite_eq_left hS]
  rfl

lemma read_inj (S : Finset (Fin t)) : Function.Injective (Y.read S) := by
  intro x y h
  funext hh
  obtain ⟨hS⟩ := hh
  have he := congrArg Subtype.val h
  rw [Y.read_apply hS,Y.read_apply hS] at he
  exact (Y.iso hS).injective (Subtype.ext he)

lemma read_surj (S : Finset (Fin t)) : Function.Surjective (Y.read S) := by
  intro w
  by_cases hS : S.Nonempty
  · let x : X.sec S := ⟨_,X.sub S w.property⟩
    refine ⟨fun _ => (Y.iso hS).symm x,Subtype.ext ?_⟩
    rw [Y.read_apply hS,LinearEquiv.apply_symm_apply]
  · refine ⟨0,?_⟩
    rw [map_zero]
    have h : X.part S ≤ (⊥ : Submodule A M) := by simp [Cover.part,hS]
    have he : w.val = 0 := h w.property
    exact Subtype.ext he.symm

lemma step_natural (h : S ⊆ T) (w : Y.part S) :
    (Y.read T (Y.step h w)).val = (Y.read S w).val := by
  by_cases hS : S.Nonempty
  · rw [Y.read_apply (hS.mono h),Y.read_apply hS,Y.step_apply hS]
    exact Y.natural hS h _
  · have h0 : w = 0 := funext fun hs => (hS hs.down).elim
    rw [h0,map_zero,map_zero,map_zero]
    rfl

def cube : Cube A t where
  obj := Y.part
  map h := Y.step h
  refl := by
    intro S x
    exact Y.read_inj S (Subtype.ext (Y.step_natural _ x))
  trans := by
    intro S T V h h' x
    apply Y.read_inj V
    apply Subtype.ext
    rw [Y.step_natural,Y.step_natural,Y.step_natural]

def forward : Y.cube.Hom X.cube where
  app := Y.read
  natural h x := Subtype.ext (Y.step_natural h x).symm

def atPart (S : Finset (Fin t)) : Y.part S ≃ₗ[A] X.part S :=
  LinearEquiv.ofBijective (Y.read S) ⟨Y.read_inj S,Y.read_surj S⟩

def backward : X.cube.Hom Y.cube where
  app S := (Y.atPart S).symm.toLinearMap
  natural := by
    intro S T h x
    apply (Y.atPart T).injective
    change Y.atPart T (Y.step h ((Y.atPart S).symm x)) =
      Y.atPart T ((Y.atPart T).symm (X.cube.map h x))
    refine Eq.trans ?_ ((Y.atPart T).apply_symm_apply _).symm
    apply Subtype.ext
    exact (Y.step_natural h _).trans (congrArg Subtype.val ((Y.atPart S).apply_symm_apply x))

end Model

end IsoComm.V19.Hilb.External

