import Proof.V24InductionStep

/-! # Extending arbitrary equivariant maps from the first open to the entire space -/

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

theorem exists_lift (hkl : k ≠ l) (hr : 1 ≤ r) (ht : r ≤ n+m)
    (f : Layers.term n m r k ⟶ Layers.term n m r l) (h : compatible (here n m r) f) :
    ∃ g : Layers.object n m k ⟶ Layers.object n m l, (here n m r).map g = f := by
  induction ht using Nat.decreasingInduction with
  | self =>
    have := topFull n m
    exact (here n m (n+m)).map_surjective f
  | of_succ r _ ih =>
    obtain ⟨u,hu,hg⟩ := step (r:=r+1) (n:=n) (m:=m) (by omega) hkl f h
    obtain ⟨g,hg'⟩ := ih (by omega) u hu
    exact ⟨g,hg g hg'⟩

theorem global (hn : 1 ≤ n+m) (hkl : k ≠ l)
    (f : Layers.term n m 1 k ⟶ Layers.term n m 1 l) (h : compatible (here n m 1) f) :
    ∃! g : Layers.object n m k ⟶ Layers.object n m l, (here n m 1).map g = f := by
  obtain ⟨g,hg⟩ := exists_lift hkl le_rfl hn f h
  exact ⟨g,hg,fun g' h' => Layers.unique hn k l (h'.trans hg.symm)⟩

theorem preserves (hn : 1 ≤ n+m)
    {g : Layers.object n m k ⟶ Layers.object n m l}
    (h : compatible (here n m 1) ((here n m 1).map g)) :
    compatible (𝟭 (ambient n m)) g :=
  fun x => Layers.intertwines hn (op n m k x) (op n m l x) (h x)

theorem inv_compatible {D : Type 1} [Category.{1} D] (F : ambient n m ⥤ D)
    (f : F.obj (Layers.object n m k) ≅ F.obj (Layers.object n m l)) (h : compatible F f.hom) :
    compatible F f.inv := by
  intro x
  rw [← cancel_epi f.hom, ← Category.assoc, ← h,Category.assoc,Iso.hom_inv_id_assoc,
    Iso.hom_inv_id,Category.comp_id]

/-- No global comparison is assumed. The two lifts are inverse by uniqueness
for endomorphisms of each of the two objects. -/
theorem iso (hn : 1 ≤ n+m) (hkl : k ≠ l)
    (f : Layers.term n m 1 k ≅ Layers.term n m 1 l) (h : compatible (here n m 1) f.hom) :
    ∃! g : Layers.object n m k ≅ Layers.object n m l,
      (here n m 1).mapIso g = f ∧ compatible (𝟭 (ambient n m)) g.hom := by
  obtain ⟨a,ha,ua⟩ := global hn hkl f.hom h
  obtain ⟨b,hb,-⟩ := global hn (Ne.symm hkl) f.inv (inv_compatible (here n m 1) f h)
  have hab : a ≫ b = 𝟙 _ := by
    apply Layers.unique hn k k
    change (here n m 1).map (a ≫ b) = (here n m 1).map (𝟙 _)
    rw [Functor.map_comp,ha,hb,Iso.hom_inv_id,CategoryTheory.Functor.map_id]
  have hba : b ≫ a = 𝟙 _ := by
    apply Layers.unique hn l l
    change (here n m 1).map (b ≫ a) = (here n m 1).map (𝟙 _)
    rw [Functor.map_comp,hb,ha,Iso.inv_hom_id,CategoryTheory.Functor.map_id]
  have ac : compatible (𝟭 (ambient n m)) a :=
    preserves hn (by rw [ha]; exact h)
  exact ⟨⟨a,b,hab,hba⟩,⟨Iso.ext ha,ac⟩,fun g hg => Iso.ext (ua g.hom (congrArg Iso.hom hg.1))⟩

end IsoComm.V23.Induction
