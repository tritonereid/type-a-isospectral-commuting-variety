import Proof.V24TestPushConcrete

/-!
# Stable images killed by evaluation at one

Only the existence of lifts of polynomial multiplication is required.
The lifts need no linear or multiplicative compatibility as a family.
The same conclusion holds when the lifts exist only on the categorical
image, and at stalks even an elementwise image-stability condition works.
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

variable {W : Ringed.Modules (Parts.inclusion s)}
    (u : W ⟶ (F s).obj (Geometric.five n m))

theorem test_zero (r : R n m) (a : W ⟶ W)
    (ha : u ≫ (F s).map (Geometric.poly r) = a ≫ u)
    (hz : u ≫ (F s).map (Tests.evOne n m) = 0) :
    u ≫ (F s).map (Tests.ev r) = 0 := by
  rw [Tests.ev,Functor.map_comp,← Category.assoc,ha,Category.assoc,hz,comp_zero]

theorem stable_finite (hz : u ≫ (F s).map (Tests.evOne n m) = 0)
    (hs : ∀ t : Gen n m, ∃ a : W ⟶ W,
      u ≫ (F s).map (Geometric.poly (generator n m t)) = a ≫ u) :
    u = 0 := by
  apply evaluations_zero s u
  intro t
  obtain ⟨a,ha⟩ := hs t
  exact test_zero s u _ a ha hz

theorem stable (hz : u ≫ (F s).map (Tests.evOne n m) = 0)
    (hs : ∀ p : R n m, ∃ a : W ⟶ W, u ≫ (F s).map (Geometric.poly p) = a ≫ u) :
    u = 0 :=
  stable_finite s u hz (fun t => hs (generator n m t))

theorem operators (a : R n m → (W ⟶ W))
    (hz : u ≫ (F s).map (Tests.evOne n m) = 0)
    (hs : ∀ p : R n m, u ≫ (F s).map (Geometric.poly p) = a p ≫ u) :
    u = 0 :=
  stable s u hz (fun p => ⟨a p,hs p⟩)

theorem stable_image (hz : u ≫ (F s).map (Tests.evOne n m) = 0)
    (hs : ∀ p : R n m, ∃ a : Limits.image u ⟶ Limits.image u,
      image.ι u ≫ (F s).map (Geometric.poly p) = a ≫ image.ι u) :
    u = 0 := by
  have hz' : image.ι u ≫ (F s).map (Tests.evOne n m) = 0 := by
    rw [← cancel_epi (factorThruImage u), ← Category.assoc, image.fac, hz, comp_zero]
  exact (image.fac u).symm.trans (by rw [stable s _ hz' hs,comp_zero])

variable (z : (Parts.openPart s).toScheme)

abbrev localRing := (Parts.U n m s.rank).toScheme.presheaf.stalk (Parts.inclusion s z)

theorem stable_stalk {A : ModuleCat.{0} (localRing s z)}
    (v : A ⟶ (atStalk s z).obj (Geometric.five n m))
    (hz : v ≫ (atStalk s z).map (Tests.evOne n m) = 0)
    (hs : ∀ (p : R n m) (x : A), ∃ y : A,
      (atStalk s z).map (Geometric.poly p) (v x) = v y) : v = 0 := by
  ext x
  apply evaluations_detect s z (v x)
  intro t
  obtain ⟨y,hy⟩ := hs (generator n m t) x
  rw [Tests.ev,Functor.map_comp,ModuleCat.comp_apply,hy,← ModuleCat.comp_apply,hz]
  rfl

theorem operators_stalk {A : ModuleCat.{0} (localRing s z)}
    (v : A ⟶ (atStalk s z).obj (Geometric.five n m))
    (a : R n m → (A ⟶ A))
    (hz : v ≫ (atStalk s z).map (Tests.evOne n m) = 0)
    (hs : ∀ p : R n m, v ≫ (atStalk s z).map (Geometric.poly p) = a p ≫ v) :
    v = 0 := by
  apply stable_stalk s z v hz
  intro p x
  exact ⟨a p x, congrArg (fun b => ModuleCat.Hom.hom b x) (hs p)⟩

end IsoComm.V23.TestPush
