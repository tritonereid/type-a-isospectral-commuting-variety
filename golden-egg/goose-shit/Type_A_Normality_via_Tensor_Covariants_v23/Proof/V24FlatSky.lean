import Proof.V23LocalSupportStalk
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Skyscraper modules for arbitrary points of schemes -/

noncomputable section
namespace IsoComm.V23.FlatPull
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
open Scheme.Modules IsoComm.V23.Support
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 72000
variable {X Y : Scheme.{0}} {M L : X.Modules} {U V : X.Opens} (x : X)
variable (N : ModuleCat.{0} (X.presheaf.stalk x))

@[instance_reducible] def scalars (U : X.Opens) : Module Γ(X,U) (PLift (x ∈ U) → N) where
  smul r s h := X.presheaf.germ U x h.down r • s h
  one_smul s := by funext h; exact (congrArg (· • s h) (map_one (X.presheaf.germ U x h.down).hom)).trans (one_smul _ _)
  mul_smul r t s := by
    funext h
    exact (congrArg (· • s h) (map_mul (X.presheaf.germ U x h.down).hom r t)).trans (mul_smul _ _ _)
  smul_zero r := by funext h; exact smul_zero (X.presheaf.germ U x h.down r)
  smul_add r a b := by funext h; exact smul_add (X.presheaf.germ U x h.down r) (a h) (b h)
  zero_smul s := by
    funext h; exact (congrArg (· • s h) (map_zero (X.presheaf.germ U x h.down).hom)).trans (zero_smul _ _)
  add_smul r t s := by
    funext h
    exact (congrArg (· • s h) (map_add (X.presheaf.germ U x h.down).hom r t)).trans (add_smul _ _ _)

def skyObj (U : X.Opens) : ModuleCat.{0} (X.ringCatSheaf.obj.obj (op U)) :=
  let := scalars x N U
  ModuleCat.of Γ(X,U) (PLift (x ∈ U) → N)

def skyRes (i : V ⟶ U) : skyObj x N U ⟶
    (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map i.op).hom).obj (skyObj x N V) :=
  ModuleCat.ofHom (X := skyObj x N U) (Y := (ModuleCat.restrictScalars
    (X.ringCatSheaf.obj.map i.op).hom).obj (skyObj x N V))
    { toFun := fun s h => s ⟨i.le h.down⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun r s => by
        funext h
        exact congrArg (· • s ⟨i.le h.down⟩) (X.presheaf.germ_res_apply i x h.down r).symm }

def skyPresheaf : PresheafOfModules.{0} X.ringCatSheaf.obj where
  obj U := skyObj x N U.unop
  map i := skyRes x N i.unop
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

lemma sky_sheaf : TopCat.Presheaf.IsSheaf
    (X := X.toTopCat) (skyPresheaf x N).presheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U s h
  let j (hx : x ∈ iSup U) := (Opens.mem_iSup.mp hx).choose
  have hj (hx : x ∈ iSup U) : x ∈ U (j hx) := (Opens.mem_iSup.mp hx).choose_spec
  refine ⟨(fun hx => s (j hx.down) ⟨hj hx.down⟩),?_,?_⟩
  · intro i
    funext hi
    have hx := le_iSup U i hi.down
    exact congrFun (h (j hx) i) ⟨show x ∈ U (j hx) ⊓ U i from ⟨hj hx,hi.down⟩⟩
  · intro t ht
    funext hx
    exact congrFun (ht (j hx.down)) ⟨hj hx.down⟩

def sky : X.Modules := ⟨skyPresheaf x N,sky_sheaf x N⟩

end IsoComm.V23.FlatPull
