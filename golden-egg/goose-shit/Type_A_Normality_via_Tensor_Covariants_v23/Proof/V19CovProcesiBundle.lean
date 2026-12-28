import Proof.V19CovProcesiDual
import Proof.V19CovProcesiLocal

/-!
# The Procesi bundle is a finite locally free sheaf
-/

noncomputable section
namespace IsoComm.V19.Hilb.Procesi
open AlgebraicGeometry CategoryTheory
open Hilb.Affine Scheme.Modules Glued
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false



open Hilb.External Hilb.Smooth Cx Coloring

theorem finite_locallyFree (n m : ℕ) :
    (P n m).IsFiniteType ∧ (P n m).IsLocallyFree := by
  apply of_trivialAt
  intro x
  obtain ⟨S,hS,p,rfl⟩ := (bAtlas n m).chart_cover x
  have : ((P n m).restrict (baseMap S hS)).IsQuasicoherent :=
    quasi_affine (F := CommRingCat.ofHom (algebraMap (A S) (U S))) (cartesian S hS)
  have := finite hS
  have := projective hS
  have : Module.Finite (A S) (Sec (baseMap S hS) (P n m)) :=
    Module.Finite.equiv (chart S hS).symm
  have : Module.Projective (A S) (Sec (baseMap S hS) (P n m)) :=
    Module.Projective.of_equiv' (chart S hS).symm
  exact trivialOfProjective (P n m) (baseMap S hS) p

instance isFiniteType (n m : ℕ) : (P n m).IsFiniteType := (finite_locallyFree n m).1

instance isLocallyFree (n m : ℕ) : (P n m).IsLocallyFree := (finite_locallyFree n m).2

end IsoComm.V19.Hilb.Procesi
