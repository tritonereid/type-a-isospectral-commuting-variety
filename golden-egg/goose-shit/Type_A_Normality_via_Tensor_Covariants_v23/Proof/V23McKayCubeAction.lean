import Proof.V23McKayCube
import Proof.V23McKayBasic

/-! # Scalar actions on a Čech presentation of Hom -/

noncomputable section
namespace IsoComm.V23.McKay.HomCube
open CategoryTheory IsoComm.V19 IsoComm.V19.Cx
variable {C : Type 1} [Category.{0} C] [Abelian C] {T : C} {t : ℕ}
  {R : Type} [CommRing R] (H : HomCube T t) (σ : R →+* (End T)ᵐᵒᵖ)

structure Action where
  [module : ∀ (X : C) (S : Finset (Fin t)), Module R ((H.cube X).obj S)]
  res_smul : ∀ (X : C) {S D : Finset (Fin t)} (h : S ⊆ D) (r : R) (x : (H.cube X).obj S),
    (H.cube X).map h (r • x) = r • (H.cube X).map h x
  map_smul : ∀ {X Y : C} (f : X ⟶ Y) S (r : R) (x : (H.cube X).obj S),
    (H.map f).app S (r • x) = r • (H.map f).app S x
  empty_smul : ∀ (X : C) (r : R) (x : T ⟶ X),
    H.empty X ((σ r).unop.asHom ≫ x) = r • H.empty X x

namespace Action

variable {H σ} (B : H.Action σ)

def cube (X : C) : Cube R t := by
  letI := B.module X
  exact {
    obj := (H.cube X).obj
    module := B.module X
    map {S D} h :=
      { toFun := (H.cube X).map h
        map_add' := map_add _
        map_smul' := B.res_smul X h }
    refl := (H.cube X).refl
    trans := (H.cube X).trans }

def map {X Y : C} (f : X ⟶ Y) : (B.cube X).Hom (B.cube Y) where
  app S :=
    { toFun := (H.map f).app S
      map_add' := map_add _
      map_smul' := B.map_smul f S }
  natural := (H.map f).natural

end Action
end IsoComm.V23.McKay.HomCube
