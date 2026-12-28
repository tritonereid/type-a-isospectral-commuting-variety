import Proof.V24TestsLocal

/-! # Descent of the evaluation sequence of the dual Procesi sheaf -/

noncomputable section
namespace IsoComm.V23.Tests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open V19 V19.Hilb V19.Hilb.Smooth V19.Cx V19.Hilb.External V19.Hilb.Glued
open V19.Hilb.Affine V19.Hilb.Affine.Descent
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 93000
set_option maxHeartbeats 570000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Procesi
variable {n m : ℕ} {S T W : Finset (Fin (count n m))}

open Cartesian Geometric

def copies (n m : ℕ) : Cartesian (bAtlas n m) where
  obj i := ModuleCat.of (A i.val) (Vector i.val)
  step := fun h => powers (inclBase h) (Gen n m)
  refl _ _ := rfl
  trans _ _ _ := rfl
  change := fun h => power_change (inclBase h) (Gen n m)

def residualStep (hS : S.Nonempty) (h : S ⊆ T) :
    Residual S →ₛₗ[inclBase h] Residual T :=
  transition _ _ _ _ (natural hS h)

lemma residualStep_mk (hS : S.Nonempty) (h : S ⊆ T) (x : Vector S) :
    residualStep hS h (drop (tests S) x) =
      drop (tests T) (powers (inclBase h) (Gen n m) x) := rfl

def residual (n m : ℕ) : Cartesian (bAtlas n m) where
  obj i := ModuleCat.of (A i.val) (Residual i.val)
  step := fun {i _} h => residualStep i.property h
  refl i x := by
    obtain ⟨y,rfl⟩ := drop_surjective (tests i.val) x
    rfl
  trans := by
    intro i j k h l x
    obtain ⟨y,rfl⟩ := drop_surjective (tests i.val) x
    rfl
  change := fun {i j} h => change_transition _ _ _ _ (natural i.property h)
    (dualExtension i.property h) (power_change _ _)

def allEvaluations (n m : ℕ) : Morphism (dualDiagram n m) (copies n m) where
  app i := tests i.val
  natural := fun {i _} h x => (Tests.natural i.property h x).symm

def quotient (n m : ℕ) : Morphism (copies n m) (residual n m) where
  app i := drop (tests i.val)
  natural _ _ := rfl

abbrev Q (n m : ℕ) := (residual n m).glue
abbrev trivial (n m : ℕ) := (copies n m).glue
abbrev inclusion (n m : ℕ) : dualBundle n m ⟶ trivial n m := (allEvaluations n m).descend
abbrev projection (n m : ℕ) : trivial n m ⟶ Q n m := (quotient n m).descend

def readQ (hS : S.Nonempty) : Sec (baseMap S hS) (Q n m) ≃ₗ[A S] Residual S :=
  (residual n m).sections ⟨S,hS⟩

def readFree (hS : S.Nonempty) : Sec (baseMap S hS) (trivial n m) ≃ₗ[A S] Vector S :=
  (copies n m).sections ⟨S,hS⟩

theorem bundle (n m : ℕ) : (Q n m).IsFiniteType ∧ (Q n m).IsLocallyFree := by
  apply Procesi.of_trivialAt
  intro y
  obtain ⟨S,hS,p,rfl⟩ := (bAtlas n m).chart_cover y
  have := residual_finite S
  have := residual_projective hS
  have : Module.Finite (A S) (Sec (baseMap S hS) (Q n m)) :=
    Module.Finite.equiv (readQ hS).symm
  have : Module.Projective (A S) (Sec (baseMap S hS) (Q n m)) :=
    Module.Projective.of_equiv' (readQ hS).symm
  exact Procesi.trivialOfProjective (Q n m) (baseMap S hS) p

end IsoComm.V23.Tests
