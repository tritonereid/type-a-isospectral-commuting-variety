import Proof.V19DepthOpenDiagram

/-! # Gluing morphisms and identifying intersections of affine charts -/

noncomputable section
namespace IsoComm.V19.Hilb.Glued
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical

namespace Atlas

variable {d : ℕ} (U : Atlas d) {X : Scheme.{0}}
  (f : ∀ S : Finset (Fin d), ∀ _hS : S.Nonempty, U.chart S ⟶ X)
  (hf : ∀ {S T : Finset (Fin d)} (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty),
    U.incl h ≫ f S hS = f T hT)

def cocone : Cocone U.diagram where
  pt := X
  ι := {
    app := fun j => f j.unop.val j.unop.property
    naturality := fun i j a =>
      (hf (leOfHom a.unop) j.unop.property i.unop.property).trans
        (Category.comp_id (f i.unop.val i.unop.property)).symm }

def desc : U.scheme ⟶ X := colimit.desc U.diagram (U.cocone f hf)

@[reassoc] lemma chart_desc (S : Finset (Fin d)) (hS : S.Nonempty) :
    U.chartMap S hS ≫ U.desc f hf = f S hS :=
  colimit.ι_desc (U.cocone f hf) (Opposite.op ⟨S,hS⟩)

theorem hom_ext {f g : U.scheme ⟶ X}
    (h : ∀ S : Finset (Fin d), ∀ hS : S.Nonempty, U.chartMap S hS ≫ f = U.chartMap S hS ≫ g) : f = g :=
  colimit.hom_ext fun i => h i.unop.val i.unop.property

lemma chart_inter {S T : Finset (Fin d)} (hS : S.Nonempty) (hT : T.Nonempty)
    (x : U.scheme) (hx : x ∈ Set.range (U.chartMap S hS))
    (hy : x ∈ Set.range (U.chartMap T hT)) :
    x ∈ Set.range (U.chartMap (S ∪ T) (hS.mono Finset.subset_union_left)) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,hy⟩ := hy
  let i := Opposite.op (⟨S,hS⟩ : Patch d)
  let j := Opposite.op (⟨T,hT⟩ : Patch d)
  obtain ⟨k,a,b,z,hz,_⟩ :=
    (Scheme.IsLocallyDirected.ι_eq_ι_iff U.diagram (i := i) (j := j) (xi := x) (xj := y)).mp hy.symm
  have h : S ∪ T ⊆ k.unop.val := Finset.union_subset (leOfHom a.unop) (leOfHom b.unop)
  let w : U.chart k.unop.val := z
  refine ⟨U.incl h w,?_⟩
  rw [← Scheme.Hom.comp_apply,U.chart_comp h _ k.unop.property]
  exact (congrArg (fun f : U.chart k.unop.val ⟶ U.scheme => f w)
    (U.chart_comp (leOfHom a.unop) hS k.unop.property).symm).trans
      (congrArg (U.chartMap S hS) hz)

end Atlas
end IsoComm.V19.Hilb.Glued
