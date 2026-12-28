import Proof.V19CxLocal

/-!
# Affine Čech complexes with common rational ambient module

A set of k+1 indices corresponds to degree k. The extra empty index
in the cube is given the zero module. We use ordinary (unaugmented)
Čech cohomological degrees in the notation H below.
-/

noncomputable section
namespace IsoComm.V19.Cech
open Cx CategoryTheory

variable {A M N U : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [AddCommGroup U] [Module A U] {t : ℕ}

structure Cover (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] (t : ℕ) where
  sec : Finset (Fin t) → Submodule A M
  mono : Monotone sec

namespace Cover

variable (X : Cover A M t)

def part (S : Finset (Fin t)) : Submodule A M :=
  if S.Nonempty then X.sec S else ⊥

theorem part_eq {S : Finset (Fin t)} (h : S.Nonempty) : X.part S = X.sec S :=
  ite_eq_left h

@[simp] lemma part_empty : X.part ∅ = ⊥ := by simp [part]

lemma sub (S : Finset (Fin t)) : X.part S ≤ X.sec S := by
  by_cases h : S.Nonempty
  · exact le_of_eq (X.part_eq h)
  · simp [part,h]

lemma mono_part : Monotone X.part := by
  intro S T h
  by_cases hS : S.Nonempty
  · rw [X.part_eq hS,X.part_eq (hS.mono h)]
    exact X.mono h
  · simp [part,hS]

def cube : Cube A t where
  obj S := X.part S
  map h := Submodule.inclusion (X.mono_part h)
  refl := fun _ => rfl
  trans := fun _ _ _ => rfl

abbrev cochain (a : ℕ) := X.cube.Term (a+1)
abbrev H (S : Submonoid A) (a : ℕ) := X.cube.H S a

/-- Honest cochain complex in the ordinary Čech grading. -/
def complex : CochainComplex (ModuleCat A) ℕ :=
  CochainComplex.of (fun a => ModuleCat.of A (X.cochain a)) (fun a =>
    ModuleCat.ofHom (X.cube.d (a+1))) (fun a => by
      rw [← ModuleCat.ofHom_comp,show X.cube.d (a+1+1) ∘ₗ X.cube.d (a+1) = 0
        from LinearMap.ext (X.cube.d_d _)]
      rfl)

variable {X : Cover A M t} {Y : Cover A N t}

theorem preserves {f : M →ₗ[A] N}
    (h : ∀ S, ∀ x ∈ X.sec S, f x ∈ Y.sec S) (S : Finset (Fin t)) :
    X.part S ≤ (Y.part S).comap f := by
  by_cases hS : S.Nonempty
  · rw [X.part_eq hS,Y.part_eq hS]
    exact fun x hx => h S x hx
  · simp [part,hS]

def morph (f : M →ₗ[A] N) (h : ∀ S, ∀ x ∈ X.sec S, f x ∈ Y.sec S) :
    X.cube.Hom Y.cube where
  app S := (f.comp (X.part S).subtype).codRestrict _ fun x => preserves h S x.property
  natural := fun _ _ => rfl

@[simp] lemma morph_apply (f : M →ₗ[A] N)
    (h : ∀ S, ∀ x ∈ X.sec S, f x ∈ Y.sec S)
    (S : Finset (Fin t)) (x : X.part S) :
    ((morph f h).app S x : Y.part S).val = f x.val := rfl

lemma value_mem (a : ℕ) (x : X.cube.Term a) (D : Cell t a) :
    (x D : X.part D.val).val ∈ X.sec D.val := X.sub _ (x D).property

lemma parts_zero (x : X.cube.Term 0) : x = 0 := by
  funext D
  apply Subtype.ext
  have h : (x D : X.part D.val).val ∈ X.part D.val := (x D).property
  have he : X.part D.val ≤ (⊥ : Submodule A M) := by
    rw [Finset.card_eq_zero.mp D.property,part_empty]
  exact he h

end Cover

def cochainMap {X : Cover A M t} {Y : Cover A N t} (f : X.cube.Hom Y.cube) :
    X.complex ⟶ Y.complex where
  f a := ModuleCat.ofHom (f.degree (a+1))
  comm' := by
    intro i j hij
    change i + 1 = j at hij
    subst j
    dsimp only [Cover.complex,CochainComplex.of]
    rw [CochainComplex.of_d,CochainComplex.of_d,← ModuleCat.ofHom_comp,← ModuleCat.ofHom_comp]
    exact congrArg ModuleCat.ofHom (LinearMap.ext (f.comm (i+1)))

end IsoComm.V19.Cech
