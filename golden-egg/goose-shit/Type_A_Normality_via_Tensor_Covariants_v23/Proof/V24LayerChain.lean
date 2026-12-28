import Proof.V24LayerFirst
import Proof.V24LayerChange

/-! # Detection of morphisms over any intermediate open by restriction to U₀ -/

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
variable {a b c : ℕ}

abbrev go (n m : ℕ) (h : a ≤ b) : stage n m a ⟶ stage n m b :=
  (space n m).homOfLE (monotone h)

lemma go_comp (n m : ℕ) (h : a ≤ b) (t : b ≤ c) :
    go n m h ≫ go n m t = go n m (h.trans t) :=
  Scheme.homOfLE_homOfLE _ _ _

lemma previous_factor (n m r : ℕ) :
    (previousIso n m r).hom ≫ go n m (Nat.sub_le r 1) = (previous n m r).ι := by
  rw [← cancel_mono (U n m r).ι, Category.assoc, go, Scheme.homOfLE_ι]
  exact previous_comp

def stepIso (n m : ℕ) (h : a ≤ b) (k : Kind) :
    (res (go n m h)).obj (term n m b k) ≅ term n m a k :=
  successive _ (U n m b).ι (object n m k) (Scheme.homOfLE_ι _ _)

theorem step_injective (n m r : ℕ) (k l : Kind) :
    Function.Injective (fun f : term n m (r+1) k ⟶ term n m (r+1) l =>
      (res (go n m (Nat.le_succ r))).map f) := by
  intro f g h
  let e := previousIso n m (r+1)
  have h' := (composite e.hom (go n m (Nat.le_succ r)) f g).mpr
    (congrArg (res e.hom).map h)
  have he := (coincide (previous_factor n m (r+1)) f g).mp h'
  cases r with
  | zero => exact first_injective _ _ k l he
  | succ r => exact restrict_injective _ _ (by omega : 2 ≤ r+1+1) k l he

theorem detect (n m r : ℕ) (k l : Kind) :
    Function.Injective (fun f : term n m r k ⟶ term n m r l =>
      (res (go n m (Nat.zero_le r))).map f) := by
  induction r with
  | zero =>
    intro f g h
    have e : go n m (Nat.zero_le 0) = 𝟙 (stage n m 0) := Scheme.homOfLE_rfl _ _
    exact (Restriction.identity _ _).mp ((coincide e f g).mp h)
  | succ r ih =>
    intro f g h
    apply step_injective n m r k l
    apply Restriction.transport (res (go n m (Nat.zero_le r))) (stepIso n m (Nat.le_succ r) k)
      (stepIso n m (Nat.le_succ r) l) ih
    exact (composite _ _ f g).mp ((coincide
      (go_comp n m (Nat.zero_le r) (Nat.le_succ r)) f g).mpr h)

end IsoComm.V23.Layers
