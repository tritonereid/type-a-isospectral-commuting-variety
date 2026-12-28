import Proof.V19CxNerveFree
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-!
# Enough injectives for diagrams on the nerve
-/

noncomputable section
namespace IsoComm.V19.Cech.Nerve
open Cx CategoryTheory CategoryTheory.Limits
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000
variable {t d : ℕ} {R : Type} [CommRing R]


variable (J : Open t → ModuleCat.{0} R)

def cofree : Diagram R t where
  obj S := ModuleCat.of R ((T : Open t) → (S ⟶ T) → J T)
  map e := ModuleCat.ofHom {
    toFun x T f := x T (e ≫ f)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  map_id _ := rfl
  map_comp _ _ := rfl

def descent (F : Diagram R t) (g : ∀ S, F.obj S ⟶ J S) : F ⟶ cofree J where
  app S := ModuleCat.ofHom {
    toFun x T f := g T (F.map f x)
    map_add' x y := by funext T f; rw [map_add,map_add]; rfl
    map_smul' r x := by funext T f; rw [map_smul,map_smul]; rfl
  }
  naturality S T e := by
    ext x
    funext U f
    change g U (F.map f (F.map e x)) = g U (F.map (e ≫ f) x)
    rw [F.map_comp,ModuleCat.comp_apply]

def value (S : Open t) : (cofree J).obj S ⟶ J S :=
  ModuleCat.ofHom {
    toFun x := x S (𝟙 S)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

lemma value_natural {X : Diagram R t} (g : X ⟶ cofree J) {S T : Open t}
    (x : X.obj S) (e : S ⟶ T) :
    (g.app T ≫ value J T) (X.map e x) = g.app S x T e := by
  change value J T ((X.map e ≫ g.app T) x) = _
  rw [g.naturality]
  rfl

instance [∀ S, Injective (J S)] : Injective (cofree J) where
  factors {X Y} g f _ := by
    let h (S : Open t) := Injective.factorThru (g.app S ≫ value J S) (f.app S)
    refine ⟨descent J Y h,?_⟩
    ext S x
    funext T e
    change h T ((f.app S ≫ Y.map e) x) = g.app S x T e
    rw [← f.naturality]
    change (f.app T ≫ h T) (X.map e x) = _
    exact (congrArg (fun k => (k : X.obj T ⟶ J T) (X.map e x))
      (Injective.comp_factorThru _ _)).trans (value_natural J g x e)

def under (X : Diagram R t) : InjectivePresentation X where
  J := cofree fun S => Injective.under (X.obj S)
  f := descent _ X fun S => Injective.ι (X.obj S)
  mono := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro S
    apply (ModuleCat.mono_iff_injective _).mpr
    intro x y h
    have he := congrFun (congrFun h S) (𝟙 S)
    change Injective.ι (X.obj S) (X.map (𝟙 S) x) = Injective.ι (X.obj S) (X.map (𝟙 S) y) at he
    rw [X.map_id] at he
    exact (ModuleCat.mono_iff_injective (Injective.ι (X.obj S))).mp inferInstance he

theorem enough (R : Type) [CommRing R] (t : ℕ) : EnoughInjectives (Diagram R t) :=
  ⟨fun X => ⟨under X⟩⟩

theorem ext_small (R : Type) [CommRing R] (t : ℕ) : HasExt.{0} (Diagram R t) := by
  have := enough R t
  exact hasExt_of_enoughInjectives _

end IsoComm.V19.Cech.Nerve

