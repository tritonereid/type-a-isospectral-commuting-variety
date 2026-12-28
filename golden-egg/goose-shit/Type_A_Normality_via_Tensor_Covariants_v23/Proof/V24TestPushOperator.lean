import Proof.V24TestPushStable

/-!
# The input-action criterion for an additive target

The finite tests factor as polynomial multiplication and the
coinvariant projection on the geometric side. A group intertwiner
annihilates this projection if its source has zero normalized
averaging. Stability under the input polynomials then annihilates
all tests.
-/

noncomputable section
namespace IsoComm.V23.TestPush
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000
open AlgebraicGeometry Scheme.Modules
open V19 V19.Hilb V19.Hilb.Glued V19.Cx
variable {n m : ℕ} {α : Type} [DecidableEq α] (s : Stratum n m α)
open V19.Hilb.Geometric V19.Hilb.Smooth V19.Hilb.Procesi

variable {D : Type 1} [Category.{0} D] [Preadditive D]
    (G : (Glued.ordered n m).Modules ⥤ D) [G.Additive]

omit [Preadditive D] [G.Additive] in
theorem eval_invariant (σ : Orderings m) :
    G.map (Geometric.perm n σ) ≫ G.map (Tests.evOne n m) = G.map (Tests.evOne n m) := by
  rw [← G.map_comp, Tests.evOne_fixed]
  exact congrArg G.map ((Fixed.beforePush n m).coinvariant σ)

variable {A I : D} {ρ : Orderings m → (A ⟶ A)} (d : Fixed.Reynolds ρ I)
    (u : A ⟶ G.obj (Geometric.five n m))
    (hu : ∀ σ, ρ σ ≫ u = u ≫ G.map (Geometric.perm n σ))

include d hu

omit [G.Additive] in
theorem eval_killed (hz : IsZero I) :
    u ≫ G.map (Tests.evOne n m) = 0 := by
  have hc (σ : Orderings m) : ρ σ ≫ u ≫ G.map (Tests.evOne n m) =
      u ≫ G.map (Tests.evOne n m) := by
    rw [← Category.assoc, hu, Category.assoc, eval_invariant]
  rw [← d.proj_desc _ hc, hz.eq_of_tgt d.proj 0, zero_comp]

theorem operator_criterion (hz : IsZero I)
    (hm : Mono (G.map (Tests.orderedRow (baseSix n m)).f))
    (hp : ∀ p : R n m, ∃ a : A ⟶ A, u ≫ G.map (Geometric.poly p) = a ≫ u) :
    u = 0 := by
  have he := eval_killed G d u hu hz
  refine joint_zero G (Tests.orderedRow (baseSix n m)).f
    (T:=fun _ : Gen n m => Geometric.six n m) (Tests.out (baseSix n m))
      (Tests.back _) (Tests.ordered_total _) hm u ?_
  intro t
  obtain ⟨a,ha⟩ := hp (generator n m t)
  rw [Tests.eval_formula, Tests.ev, G.map_comp, ← Category.assoc, ha,
    Category.assoc, he, comp_zero]

end IsoComm.V23.TestPush
