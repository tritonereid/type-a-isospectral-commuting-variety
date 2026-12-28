import Proof.V19DepthOpenAtlas

/-! # The affine gluing diagram is locally directed -/

noncomputable section
namespace IsoComm.V19.Hilb.Glued
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical

namespace Atlas
variable {d : ℕ} (U : Atlas d) {S T V : Finset (Fin d)}

lemma common_chart (h : S ⊆ T) (g : S ⊆ V) (i : ↥S)
    (x : U.chart T) (y : U.chart V) (e : U.incl h x = U.incl g y) :
    ∃ z : U.chart (T ∪ V), U.incl Finset.subset_union_left z = x ∧
      U.incl Finset.subset_union_right z = y := by
  have h' : S ⊆ T ∪ V := h.trans Finset.subset_union_left
  have hx := (U.in_incl h i _).mp (Set.mem_range_self x)
  have hy := (U.in_incl g i _).mp (Set.mem_range_self y)
  rw [← e] at hy
  have hz : U.incl h x ∈ Set.range (U.incl h') := by
    apply (U.in_incl h' i _).mpr
    intro j hj
    exact (Finset.mem_union.mp hj).elim (hx j) (hy j)
  obtain ⟨z,hz⟩ := hz
  refine ⟨z,?_,?_⟩
  · have := U.incl_open h i
    apply (U.incl h).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply,incl_comp]
    exact hz
  · have := U.incl_open g i
    apply (U.incl g).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply,incl_comp]
    exact hz.trans e

instance locallyDirected : (U.diagram ⋙ Scheme.forget).IsLocallyDirected where
  cond := by
    intro i j k fi fj x y h
    let l : Patch d :=
      ⟨i.unop.val ∪ j.unop.val,i.unop.property.mono Finset.subset_union_left⟩
    let hi : i.unop ⟶ l := homOfLE (show i.unop ≤ l from Finset.subset_union_left)
    let hj : j.unop ⟶ l := homOfLE (show j.unop ≤ l from Finset.subset_union_right)
    refine ⟨Opposite.op l,hi.op,hj.op,?_⟩
    exact U.common_chart (leOfHom fi.unop) (leOfHom fj.unop)
      ⟨k.unop.property.choose,k.unop.property.choose_spec⟩ x y h

def scheme : Scheme.{0} := colimit U.diagram

def openCover : U.scheme.OpenCover := Scheme.IsLocallyDirected.openCover U.diagram

def chartMap (S : Finset (Fin d)) (hS : S.Nonempty) : U.chart S ⟶ U.scheme :=
  colimit.ι U.diagram (Opposite.op ⟨S,hS⟩)

instance chart_open (S : Finset (Fin d)) (hS : S.Nonempty) :
    IsOpenImmersion (U.chartMap S hS) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι U.diagram (Opposite.op ⟨S,hS⟩)))

lemma chart_comp (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) :
    U.incl h ≫ U.chartMap S hS = U.chartMap T hT :=
  colimit.w U.diagram (homOfLE (show (⟨S,hS⟩ : Patch d) ≤ ⟨T,hT⟩ from h)).op

lemma chart_cover (x : U.scheme) :
    ∃ S, ∃ hS : S.Nonempty, x ∈ Set.range (U.chartMap S hS) := by
  obtain ⟨i,t,e⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective U.diagram x
  exact ⟨i.unop.val,i.unop.property,t,e⟩

end Atlas
end IsoComm.V19.Hilb.Glued
