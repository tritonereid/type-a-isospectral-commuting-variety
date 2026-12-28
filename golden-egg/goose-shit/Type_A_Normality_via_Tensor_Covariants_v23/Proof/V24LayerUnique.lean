import Proof.V24LayerLift
import Proof.V24LayerCompose

/-! # In Proposition 5.1 equality can be checked over the first open -/

noncomputable section
namespace IsoComm.V23.Layers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open V19 V19.Cx V19.Stratum Parts
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 590000
set_option synthInstance.maxHeartbeats 82000
variable {n m r : ℕ}

open Support Restriction

lemma previous_agreement {K L : DerivedCategory.Plus (space n m).Modules}
    (f g : K ⟶ L) :
    (onOpen (U n m (r-1))).map f = (onOpen (U n m (r-1))).map g ↔
    (onOpen (previous n m r)).map ((onOpen (U n m r)).map f) =
      (onOpen (previous n m r)).map ((onOpen (U n m r)).map g) :=
  (Restriction.of_iso (previousIso n m r) _ _).symm.trans
    (((composite _ _ f g).symm.trans (coincide previous_comp f g)).trans
      (composite _ _ f g))

lemma full (n m : ℕ) : U n m (n+m) = ⊤ := by
  apply top_unique
  intro p _
  exact Nat.sub_le _ _

variable {k l : Kind} {f g : object n m k ⟶ object n m l}

lemma agreement (hr : 1 ≤ r)
    (h : (onOpen (U n m 1)).map f = (onOpen (U n m 1)).map g) :
    (onOpen (U n m r)).map f = (onOpen (U n m r)).map g := by
  induction r, hr using Nat.le_induction with
  | base => exact h
  | succ r hr ih =>
    exact restrict_injective n m (by omega : 2 ≤ r+1) k l
      ((previous_agreement f g).mp ih)

lemma agreement_top
    (h : (onOpen (U n m (n+m))).map f = (onOpen (U n m (n+m))).map g) : f = g := by
  rw [full] at h
  exact (Restriction.top f g).mp h

theorem unique (hnm : 1 ≤ n+m) (k l : Kind) :
    Function.Injective (fun f : object n m k ⟶ object n m l => (onOpen (U n m 1)).map f) :=
  fun _ _ h => agreement_top (agreement hnm h)

theorem intertwines (hnm : 1 ≤ n+m) (a : object n m k ⟶ object n m k)
    (b : object n m l ⟶ object n m l)
    (h : (onOpen (U n m 1)).map a ≫ (onOpen (U n m 1)).map f =
      (onOpen (U n m 1)).map f ≫ (onOpen (U n m 1)).map b) :
    a ≫ f = f ≫ b := by
  apply unique hnm k l
  simpa only [Functor.map_comp] using h

end IsoComm.V23.Layers
