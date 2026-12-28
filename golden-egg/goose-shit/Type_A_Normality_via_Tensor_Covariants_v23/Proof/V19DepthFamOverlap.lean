import Proof.V19DepthFamAffine

/-! # Equality on chart overlaps and factorization of test morphisms -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Global
open MvPolynomial
variable {n m : ℕ} {S W : Finset (Fin (count n m))}

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {T B D : Type} [CommRing T] [CommRing B] [CommRing D]
  [Algebra ℂ T] [Algebra ℂ B] [Algebra ℂ D]

set_option backward.isDefEq.respectTransparency.types false

lemma chart_of_range (F : Points n m T) (a : ↥S)
    (h : Set.range F.val ⊆ Set.range (Glued.baseMap S (has a))) :
    ∃ f : A S →ₐ[ℂ] T, chart a f = F := by
  let j := Glued.baseMap S (has a)
  let g := IsOpenImmersion.lift j F.val h
  have hg : g ≫ j = F.val := IsOpenImmersion.lift_fac _ _ _
  have hs : g ≫ scal (A S) = scal T := by
    have e : j ≫ Glued.structureMap n m = scal (A S) :=
      Glued.baseMap_structureMap _ _
    rw [← e,← Category.assoc,hg,F.property]
  obtain ⟨f,hf⟩ := contra_surj g hs
  exact ⟨f,Subtype.ext ((congrArg (· ≫ j) hf).trans hg)⟩

lemma chart_range (a : ↥S) (f : A S →ₐ[ℂ] T) :
    Set.range (chart a f).val ⊆ Set.range (Glued.baseMap S (has a)) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨contramap f x,rfl⟩

theorem chart_eq (a : ↥S) (b : ↥W) (f : A S →ₐ[ℂ] T) (g : A W →ₐ[ℂ] T) :
    chart a f = chart b g ↔ value a f = value b g := by
  let c : ↥(S ∪ W) := ⟨a.val,Finset.mem_union_left W a.property⟩
  have l : S ⊆ S ∪ W := Finset.subset_union_left
  have r : W ⊆ S ∪ W := Finset.subset_union_right
  constructor
  · intro h
    have hsub : Set.range (chart a f).val ⊆ Set.range (Glued.baseMap (S ∪ W) (has c)) := by
      intro x hx
      exact (Glued.bAtlas n m).chart_inter (has a) (has b) x (chart_range a f hx)
        (chart_range b g (h ▸ hx))
    obtain ⟨v,hv⟩ := chart_of_range (chart a f) c hsub
    have hf := chart_inj a ((chart_sub a c l v).trans hv)
    have hg := chart_inj b ((chart_sub b c r v).trans (hv.trans h))
    rw [← hf,← hg,value_sub a c,value_sub b c]
  · intro h
    have hsub := (value_in a f).union (show (value a f).InChart W by
      rw [h]
      exact value_in b g)
    obtain ⟨v,hv⟩ := value_surj c (value a f) hsub
    have hf := value_inj a ((value_sub a c l v).trans hv)
    have hg := value_inj b ((value_sub b c r v).trans (hv.trans h))
    rw [← hf,← hg,chart_sub a c,chart_sub b c]

end Global
end IsoComm.V19.Hilb.Frame

