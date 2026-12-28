import Proof.V24FixedUniversal
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.Linear

/-!
# From termwise invariants to a split averaging operator

For a complex of modules a degreewise injective inclusion whose image
consists exactly of the fixed vectors admits a projection by averaging.
The inclusion used to build the splitting is the original chain map.
-/

noncomputable section
namespace IsoComm.V23.Fixed
open CategoryTheory
variable {G : Type*} [Group G] [Fintype G] {R : Type*} [CommRing R]

section Linear
variable {C : Type*} [Category* C] [Preadditive C] [Linear R C]
variable {X I : C} {ρ : G → (X ⟶ X)}

/-- Split the average through a given subobject containing all invariant maps. -/
def ofLinear (a : Laws ρ) (w : R) (hw : w * (Fintype.card G : R) = 1)
    (i : I ⟶ X) (hi : Mono i) (hf : ∀ g, i ≫ ρ g = i)
    (lift : ∀ f : X ⟶ X, (∀ g, f ≫ ρ g = f) → ∃ p : X ⟶ I, p ≫ i = f) :
    Reynolds ρ I := by
  have h := lift (w • (∑ g, ρ g)) (fun g => by rw [Linear.smul_comp, a.sum_fixed])
  refine ⟨a, i, h.choose, w • 𝟙 X, ?_, ?_, ?_, ?_⟩
  · apply (cancel_mono i).mp
    rw [Category.assoc, h.choose_spec, Linear.comp_smul, Preadditive.comp_sum]
    simp only [hf]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul, hw,
      one_smul, Category.id_comp]
  · rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul,
      mul_comm, hw, one_smul]
  · rw [h.choose_spec, Linear.comp_smul, Category.comp_id]
  · rw [h.choose_spec, Linear.smul_comp, Category.id_comp]

end Linear

section Module
universe v
variable {M N : ModuleCat.{v} R}

private theorem linearLift (i : M ⟶ N) (hi : Function.Injective i) (f : N ⟶ N)
    (h : ∀ x : N, ∃ y : M, i y = f x) : ∃ p : N ⟶ M, p ≫ i = f := by
  choose p hp using h
  let l : N →ₗ[R] M := {
    toFun := p
    map_add' := fun x y => hi (by rw [map_add, hp, hp, hp, map_add])
    map_smul' := fun b x => hi (by rw [map_smul, hp, hp, map_smul, RingHom.id_apply]) }
  exact ⟨ModuleCat.ofHom l, ModuleCat.hom_ext (LinearMap.ext hp)⟩

variable {X I : CochainComplex (ModuleCat.{v} R) ℕ} {ρ : G → (X ⟶ X)}

private theorem complexLift (i : I ⟶ X) (hi : ∀ q, Function.Injective (i.f q))
    (f : X ⟶ X) (h : ∀ q (x : X.X q), ∃ y : I.X q, i.f q y = f.f q x) :
    ∃ p : X ⟶ I, p ≫ i = f := by
  choose p hp using fun q => linearLift (i.f q) (hi q) (f.f q) (h q)
  have hm (q : ℕ) : Mono (i.f q) :=
    ⟨fun _ _ h' => ModuleCat.hom_ext (LinearMap.ext fun x =>
        hi q (congrArg (fun u => u.hom x) h'))⟩
  let u : X ⟶ I := {
    f := p
    comm' := by
      intro q r _
      apply (cancel_mono (i.f r)).mp
      rw [Category.assoc, Category.assoc, hp, ← i.comm, ← Category.assoc, hp, f.comm] }
  exact ⟨u, HomologicalComplex.hom_ext _ _ hp⟩

/-- The complex of termwise invariants realizes the categorical fixed part. -/
def ofComplex (a : Laws ρ) (w : R) (hw : w * (Fintype.card G : R) = 1)
    (i : I ⟶ X)
    (hi : ∀ q, Function.Injective (i.f q))
    (hf : ∀ q g (y : I.X q), (ρ g).f q (i.f q y) = i.f q y)
    (hs : ∀ q (x : X.X q), (∀ g, (ρ g).f q x = x) → ∃ y : I.X q, i.f q y = x) :
    Reynolds ρ I := by
  refine ofLinear a w hw i ?_ ?_ ?_
  · constructor
    intro T u v h
    refine HomologicalComplex.hom_ext _ _ (fun q => ModuleCat.hom_ext (LinearMap.ext ?_))
    intro x
    apply hi q
    exact congrArg (fun f : T ⟶ X => f.f q x) h
  · exact fun g => HomologicalComplex.hom_ext _ _ (fun q =>
      ModuleCat.hom_ext (LinearMap.ext (hf q g)))
  · intro f h
    refine complexLift i hi f (fun q x => hs q _ (fun g => ?_))
    exact congrArg (fun u : X ⟶ X => u.f q x) (h g)

end Module
end IsoComm.V23.Fixed
