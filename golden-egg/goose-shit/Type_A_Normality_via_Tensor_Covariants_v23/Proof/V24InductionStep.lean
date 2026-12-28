import Proof.V24InductionTransport
import Proof.V24TestPushExtension
import Proof.V24ForwardExtension

/-! # The two equivariant lifting steps as a single restriction theorem -/

noncomputable section
namespace IsoComm.V23.Induction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000
set_option synthInstance.maxHeartbeats 92000
open Restriction

open V19 V19.Cx V19.Hilb V19.Hilb.Compare Layers Parts
variable {n m r : ℕ} {k l : Kind}

abbrev inputs (n m : ℕ) := Orderings m ⊕ R n m

def op (n m : ℕ) : (k : Kind) → inputs n m → (Layers.object n m k ⟶ Layers.object n m k)
  | false, .inl σ => covS n σ
  | false, .inr q => covQ q
  | true, .inl σ => transformS n σ
  | true, .inr q => transformQ q

def compatible {D : Type 1} [Category.{1} D] (F : ambient n m ⥤ D)
    (f : F.obj (Layers.object n m k) ⟶ F.obj (Layers.object n m l)) : Prop :=
  ∀ x : inputs n m, F.map (op n m k x) ≫ f = f ≫ F.map (op n m l x)

theorem layer (hr : 2 ≤ r) (hkl : k ≠ l)
    (v : partialObject n m r k ⟶ partialObject n m r l)
    (h : compatible (below n m r) v) :
    ∃ u : Layers.term n m r k ⟶ Layers.term n m r l, (forgetLayer n m r).map u = v ∧
      compatible (here n m r) u := by
  have ho : obstruction hr v = 0 := by
    cases k <;> cases l
    · exact (hkl rfl).elim
    · exact TestPush.obstruction_zero hr v (fun σ => h (.inl σ)) (fun q => h (.inr q))
    · exact Forward.obstruction_zero hr v (fun σ => h (.inl σ)) (fun q => h (.inr q))
    · exact (hkl rfl).elim
  obtain ⟨u,hu,-⟩ := (vanishing_iff hr v).mp ho
  refine ⟨u,hu,fun x => ?_⟩
  apply lift_intertwines hr
  rw [hu]
  exact h x

theorem step (hr : 2 ≤ r) (hkl : k ≠ l)
    (f : Layers.term n m (r-1) k ⟶ Layers.term n m (r-1) l)
    (h : compatible (here n m (r-1)) f) :
    ∃ u : Layers.term n m r k ⟶ Layers.term n m r l, compatible (here n m r) u ∧
      ∀ g : Layers.object n m k ⟶ Layers.object n m l,
        (here n m r).map g = u → (here n m (r-1)).map g = f := by
  obtain ⟨v,hv,hg⟩ := previous n m r (A:=Layers.object n m k) (B:=Layers.object n m l) f
  obtain ⟨u,hu,hs⟩ := layer hr hkl v (fun x => hv _ _ (h x))
  refine ⟨u,hs,fun g he => hg g ?_⟩
  exact (congrArg (forgetLayer n m r).map he).trans hu

end IsoComm.V23.Induction
