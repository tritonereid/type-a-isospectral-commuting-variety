import Proof.V19DepthPostLift

/-! # A criterion for equivariant derived comparison in degree zero -/

noncomputable section
namespace IsoComm.V19.Postnikov
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{max u v} C]
variable {X Y : DerivedCategory C}

variable {ι : Type w} {u : ι → (X ⟶ X)} {v : ι → (Y ⟶ Y)}

/-- Equivariance of a morphism on degree-zero cohomology. -/
def Compatible (u : ι → (X ⟶ X)) (v : ι → (Y ⟶ Y))
    (f : (homologyFunctor C 0).obj X ⟶ (homologyFunctor C 0).obj Y) :=
  ∀ j, (homologyFunctor C 0).map (u j) ≫ f = f ≫ (homologyFunctor C 0).map (v j)

lemma Compatible.restrict (d : ℕ) {f} (h : Compatible u v f) :
    Compatible (fun j => (low d).map (u j)) v
      ((homologyFunctor C 0).map (inclusion d X) ≫ f) := by
  intro j
  rw [← Category.assoc,← Functor.map_comp,natural_low,Functor.map_comp,
    Category.assoc,h j,Category.assoc]

lemma Compatible.symm {e : (homologyFunctor C 0).obj X ≅ (homologyFunctor C 0).obj Y}
    (h : Compatible u v e.hom) : Compatible v u e.inv := by
  intro j
  rw [← cancel_epi e.hom,← Category.assoc,← h j,Category.assoc,
    Iso.hom_inv_id_assoc,Iso.hom_inv_id,Category.comp_id]

theorem lift (d : ℕ) [X.IsGE 0] [X.IsLE d] [Y.IsGE 0] (h : Separated X Y d)
    (h' : Unobstructed u v d)
    (g : (homologyFunctor C 0).obj X ⟶ (homologyFunctor C 0).obj Y)
    (hg : Compatible u v g) : ∃ f : X ⟶ Y, (homologyFunctor C 0).map f = g := by

  induction d generalizing X with
  | zero => exact (base_bijective 0 X Y).2 g
  | succ d ih =>
    have : X.IsLE ((d : ℤ)+1) := by simpa using (inferInstance : X.IsLE (d+1 : ℕ))
    obtain ⟨t,ht⟩ := ih h.low h'.low _ (hg.restrict d)
    have he (j : ι) : (low d).map (u j) ≫ t = t ≫ v j := by
      apply equivariant d h.low
      rw [ht]
      exact hg.restrict d j
    obtain ⟨f,hf⟩ := extend_action h' t he
    refine ⟨f,?_⟩
    have hι := cohom_low d 0 X (by omega)
    rw [← cancel_epi ((homologyFunctor C 0).map (inclusion d X)),← Functor.map_comp,hf,ht]

/-- A degree-zero comparison lifts to an isomorphism in the derived
category. All prescribed input endomorphisms are intertwined. -/
theorem compare (a b : ℕ) [X.IsGE 0] [X.IsLE a] [Y.IsGE 0] [Y.IsLE b]
    (hXX : Separated X X a) (hXY : Separated X Y a)
    (hYX : Separated Y X b) (hYY : Separated Y Y b)
    (h₁ : Unobstructed u v a) (h₂ : Unobstructed v u b)
    (e : (homologyFunctor C 0).obj X ≅ (homologyFunctor C 0).obj Y)
    (he : Compatible u v e.hom) :
    ∃ E : X ≅ Y, (homologyFunctor C 0).map E.hom = e.hom ∧
      ∀ j, u j ≫ E.hom = E.hom ≫ v j := by
  obtain ⟨f,hf⟩ := lift a hXY h₁ _ he
  obtain ⟨g,hg⟩ := lift b hYX h₂ _ he.symm

  have hfg : f ≫ g = 𝟙 X := by
    apply faithful a hXX
    simp only [Functor.map_comp,hf,hg,Iso.hom_inv_id]
    exact ((homologyFunctor C 0).map_id X).symm
  have hgf : g ≫ f = 𝟙 Y := by
    apply faithful b hYY
    simp only [Functor.map_comp,hf,hg,Iso.inv_hom_id]
    exact ((homologyFunctor C 0).map_id Y).symm
  refine ⟨⟨f,g,hfg,hgf⟩,hf,fun j => ?_⟩
  apply equivariant a hXY
  change _ ≫ (homologyFunctor C 0).map f = (homologyFunctor C 0).map f ≫ _
  rw [hf]
  exact he j

end IsoComm.V19.Postnikov
