import Proof.V23DirectAugment
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-!
# A Čech presentation for morphisms from a fixed object
-/

noncomputable section
namespace IsoComm.V23.McKay
open CategoryTheory IsoComm.V19 IsoComm.V19.Cx
variable {C : Type 1} [Category.{0} C] [Abelian C] (T : C) (t : ℕ)

structure HomCube where
  cube : C → Cube ℤ t
  map : ∀ {X Y : C}, (X ⟶ Y) → (cube X).Hom (cube Y)
  comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) D x,
    (map g).app D ((map f).app D x) = (map (f ≫ g)).app D x
  zero : ∀ (X Y : C) D x, (map (0 : X ⟶ Y)).app D x = 0
  empty : ∀ X, (T ⟶ X) ≃ₗ[ℤ] (cube X).obj ∅
  empty_map : ∀ {X Y : C} (f : X ⟶ Y) (x : T ⟶ X),
    (map f).app ∅ (empty X x) = empty Y (x ≫ f)
  exact : ∀ (X : C) [Injective X], Cech.Direct.Exact (cube X)
  inj : ∀ (X : C) [Injective X], Function.Injective ((cube X).d 0)

structure HomCube.Acyclic {T : C} {t : ℕ} (H : HomCube T t)
    {M : C} (I : InjectiveResolution M) : Prop where
  mono : ∀ D : Finset (Fin t), D.Nonempty → Function.Injective ((H.map (I.ι.f 0)).app D)
  start : ∀ D : Finset (Fin t), D.Nonempty → Function.Exact
    ((H.map (I.ι.f 0)).app D) ((H.map (I.cocomplex.d 0 1)).app D)
  higher : ∀ D : Finset (Fin t), D.Nonempty → ∀ i : ℕ, Function.Exact
    ((H.map (I.cocomplex.d i (i+1))).app D)
    ((H.map (I.cocomplex.d (i+1) (i+2))).app D)

def HomCube.PositiveExact {T : C} {t : ℕ} (H : HomCube T t) (M : C) : Prop :=
  ∀ (d : ℕ) (x : (H.cube M).Term (d+2)), (H.cube M).d (d+2) x = 0 →
    ∃ y, (H.cube M).d (d+1) y = x

end IsoComm.V23.McKay
