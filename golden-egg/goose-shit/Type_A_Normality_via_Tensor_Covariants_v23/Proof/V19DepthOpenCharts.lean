import Proof.V19DepthOpenSub
import Proof.V19CxDen
import Proof.V19Bundle

/-! # The ordered and invariant determinant schemes -/

noncomputable section
namespace IsoComm.V19.Hilb.Glued
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical

open IsoComm.V19.Hilb.Shrink

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

lemma rat_one (i j : Fin (count n m)) : rat i j * rat j i = (1 : K n m) :=
  (rat_rat _ _ _).trans (rat_self _)

lemma rat_base {i : Fin (count n m)} (hi : i ∈ S) (j : Fin (count n m)) :
    rat i j ∈ Hilb.base n m S :=
  ⟨rat_mem hi _,ratio_fixed (index n m j).val _⟩

lemma base_mono (h : S ⊆ T) : Hilb.base n m S ≤ Hilb.base n m T :=
  fun _ hx => ⟨ordered_mono h hx.1,hx.2⟩

lemma clear_base {i : Fin (count n m)} (hi : i ∈ S) {x : K n m}
    (hx : x ∈ Hilb.base n m T) :
    ∃ a : ℕ, Hilb.Shrink.den i S T ^ a * x ∈ Hilb.base n m S := by
  obtain ⟨a,ha⟩ := clear_ordered hi hx.1
  have hm : Hilb.Shrink.den i S T ∈ Hilb.base n m S := by
    unfold Hilb.Shrink.den
    exact prod_mem fun j _ => by split <;> [exact one_mem _; exact rat_base hi j]
  refine ⟨a,ha,fun τ => ?_⟩
  rw [map_mul,map_pow,hm.2 τ,hx.2 τ]

def uAtlas (n m : ℕ) : Atlas (count n m) :=
  ofSubrings (fun S => (Hilb.ordered n m S).toSubring) (fun _ _ h => ordered_mono h)
    rat (fun _ _ hi j => rat_mem hi j) rat_one (fun hi _ hx => clear_ordered hi hx)

def bAtlas (n m : ℕ) : Atlas (count n m) :=
  ofSubrings (Hilb.base n m) (fun _ _ h => base_mono h)
    rat (fun _ _ hi j => rat_base hi j) rat_one (fun hi _ hx => clear_base hi hx)

/-- Scheme of ordered points, with n spectator pairs of coordinates. -/
abbrev ordered (n m : ℕ) : Scheme.{0} := (uAtlas n m).scheme

/-- Hilbert chart scheme, with n spectator pairs of coordinates. -/
abbrev base (n m : ℕ) : Scheme.{0} := (bAtlas n m).scheme

abbrev orderedCover (n m : ℕ) : (ordered n m).OpenCover := (uAtlas n m).openCover
abbrev baseCover (n m : ℕ) : (base n m).OpenCover := (bAtlas n m).openCover

abbrev orderedMap (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    Spec (.of (U S)) ⟶ ordered n m := (uAtlas n m).chartMap S hS

abbrev baseMap (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    Spec (.of (Hilb.base n m S)) ⟶ base n m := (bAtlas n m).chartMap S hS

lemma orderedMap_comp (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (ordered_mono h)).toRingHom) ≫
      orderedMap S hS = orderedMap T hT := (uAtlas n m).chart_comp h hS hT

lemma baseMap_comp (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) :
    Spec.map (CommRingCat.ofHom (inclBase h)) ≫ baseMap S hS = baseMap T hT :=
  (bAtlas n m).chart_comp h hS hT

end IsoComm.V19.Hilb.Glued
