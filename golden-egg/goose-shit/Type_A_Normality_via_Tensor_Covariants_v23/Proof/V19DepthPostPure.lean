import Proof.V19DepthPostTrunc

/-! # Morphisms between objects concentrated in a single degree -/

noncomputable section
namespace IsoComm.V19.Postnikov
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{max u v} C]
variable {X Y : DerivedCategory C}

lemma pure_bijective (n : ℤ) (X Y : DerivedCategory C)
    [X.IsGE n] [X.IsLE n] [Y.IsGE n] [Y.IsLE n] :
    Function.Bijective (fun f : X ⟶ Y => (homologyFunctor C n).map f) := by
  let s := singleFunctor C n
  let H := homologyFunctor C n
  let ε := singleFunctorCompHomologyFunctorIso C n
  obtain ⟨A,⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X n
  obtain ⟨B,⟨d⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Y n
  let E : H.obj X ≅ A := H.mapIso e ≪≫ ε.app A
  let D : H.obj Y ≅ B := H.mapIso d ≪≫ ε.app B
  have hh (u : A ⟶ B) : H.map (e.hom ≫ s.map u ≫ d.inv) = E.hom ≫ u ≫ D.inv := by
    have he : H.map (s.map u) = ε.hom.app A ≫ u ≫ ε.inv.app B := by
      rw [← cancel_mono (ε.hom.app B)]
      rw [Category.assoc,Category.assoc,ε.inv_hom_id_app]
      change _ = ε.hom.app A ≫ u ≫ 𝟙 B
      rw [Category.comp_id]
      exact ε.hom.naturality u
    simp only [Functor.map_comp,he,E,D,Iso.trans_hom,Iso.trans_inv,
      Functor.mapIso_hom,Functor.mapIso_inv,Iso.app_hom,Iso.app_inv,Category.assoc]

  constructor
  · intro f g h
    obtain ⟨u,hu⟩ := s.map_surjective (e.inv ≫ f ≫ d.hom)
    obtain ⟨v,hv⟩ := s.map_surjective (e.inv ≫ g ≫ d.hom)
    have hf : e.hom ≫ s.map u ≫ d.inv = f := by rw [hu]; simp
    have hg : e.hom ≫ s.map v ≫ d.inv = g := by rw [hv]; simp
    change H.map f = H.map g at h
    rw [← hf,← hg,hh u,hh v,cancel_epi,cancel_mono] at h
    rw [← hf,← hg,h]
  · intro f
    refine ⟨e.hom ≫ s.map (E.inv ≫ f ≫ D.hom) ≫ d.inv,?_⟩
    change H.map _ = _
    rw [hh]
    simp

def pureIso (n : ℤ) (X : DerivedCategory C) [X.IsGE n] [X.IsLE n] :
    X ≅ (singleFunctor C n).obj ((homologyFunctor C n).obj X) := by
  let h := exists_iso_singleFunctor_obj_of_isGE_of_isLE X n
  let A := h.choose
  let e : X ≅ (singleFunctor C n).obj A := h.choose_spec.some
  exact e ≪≫ (singleFunctor C n).mapIso
    ((homologyFunctor C n).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso C n).app A).symm


lemma pureIso_homology (n : ℤ) (X : DerivedCategory C) [X.IsGE n] [X.IsLE n] :
    (homologyFunctor C n).map (pureIso n X).hom ≫
      (singleFunctorCompHomologyFunctorIso C n).hom.app ((homologyFunctor C n).obj X) = 𝟙 _ := by
  let s := singleFunctor C n
  let H := homologyFunctor C n
  let ε := singleFunctorCompHomologyFunctorIso C n
  let h := exists_iso_singleFunctor_obj_of_isGE_of_isLE X n
  let A := h.choose
  let e : X ≅ s.obj A := h.choose_spec.some
  let E : H.obj X ≅ A := H.mapIso e ≪≫ ε.app A
  have he : H.map (s.map E.inv) ≫ ε.hom.app (H.obj X) = ε.hom.app A ≫ E.inv :=
    ε.hom.naturality E.inv
  change H.map (e.hom ≫ s.map E.inv) ≫ ε.hom.app (H.obj X) = 𝟙 _
  rw [Functor.map_comp,Category.assoc,he,← Category.assoc]
  exact E.hom_inv_id


@[reassoc] lemma pureIso_natural (n : ℤ) [X.IsGE n] [X.IsLE n] [Y.IsGE n] [Y.IsLE n]
    (f : X ⟶ Y) : f ≫ (pureIso n Y).hom = (pureIso n X).hom ≫
      (singleFunctor C n).map ((homologyFunctor C n).map f) := by
  apply (pure_bijective n X ((singleFunctor C n).obj ((homologyFunctor C n).obj Y))).1
  let ε := singleFunctorCompHomologyFunctorIso C n
  let H := homologyFunctor C n
  let s := singleFunctor C n
  have he : H.map (s.map (H.map f)) ≫ ε.hom.app (H.obj Y) =
      ε.hom.app (H.obj X) ≫ H.map f := ε.hom.naturality (H.map f)
  change H.map _ = H.map _
  rw [Functor.map_comp,Functor.map_comp,← cancel_mono (ε.hom.app (H.obj Y)),
    Category.assoc,Category.assoc,he]
  rw [← Category.assoc (H.map (pureIso n X).hom),pureIso_homology,pureIso_homology]
  simp [H]

lemma base_bijective (n : ℤ) (X Y : DerivedCategory C)
    [X.IsGE n] [X.IsLE n] [Y.IsGE n] :
    Function.Bijective (fun f : X ⟶ Y => (homologyFunctor C n).map f) := by
  have hi := cohom_low n n Y le_rfl
  let e := asIso ((homologyFunctor C n).map (inclusion n Y))
  have h := pure_bijective n X ((low n).obj Y)
  constructor
  · intro f g hh
    obtain ⟨u,hu⟩ := TStructure.t.liftTruncLE_aux f n
    obtain ⟨v,hv⟩ := TStructure.t.liftTruncLE_aux g n
    change (homologyFunctor C n).map f = (homologyFunctor C n).map g at hh
    rw [hu,hv,Functor.map_comp,Functor.map_comp,cancel_mono] at hh
    rw [hu,hv,h.1 hh]
  · intro f
    obtain ⟨u,hu⟩ := h.2 (f ≫ e.inv)
    refine ⟨u ≫ inclusion n Y,?_⟩
    change (homologyFunctor C n).map u = _ at hu
    change (homologyFunctor C n).map _ = _
    rw [Functor.map_comp,hu,Category.assoc]
    exact (congrArg (f ≫ ·) e.inv_hom_id).trans (Category.comp_id _)

end IsoComm.V19.Postnikov
