import Proof.V19CovEdgeMain
import Proof.V19DepthImage

/-!
# Two tests in the nonnegative complex model

The first test uses strict depth in every preceding term. The second
uses weak depth in every positive term and a finite splitting at zero.
-/

noncomputable section
namespace IsoComm.V19.Edge
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian DerivedCategory Hyper
attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] (K : Hyper.Complex R) (N : ModuleCat.{0} R) (r : ℕ)
    {ι : Type*} (T : ι → (K ⟶ K))

abbrev emb := ComplexShape.embeddingUpNat

theorem edge_nat
    (hd : ∀ j : ℕ, j < r → (↑(r-j+1) : ℕ∞) ≤ N.depth (K.X j))
    (hr : ∀ g : N ⟶ K.X r, (∀ i, g ≫ (T i).f r = 0) → g = 0)
    (f : (singleFunctor _ (r : ℤ)).obj N ⟶ image K)
    (h : ∀ i, f ≫ imageMap (T i) = 0) : f = 0 := by
  refine edge (K.extend emb) 0 N r (fun i => HomologicalComplex.extendMap (T i) emb)
    r (by simp) ?_ ?_ f h
  · intro j hj hj' t ht
    have e : emb.f j.toNat = j := Int.toNat_of_nonneg hj
    let u := K.extendXIso emb e
    refine single_test.{0,1,0} t j (t-j).toNat (by omega) _ _ ?_
    apply ModuleCat.subsingleton_ext_of_lt_depth
    rw [ModuleCat.depth_eq_of_linearEquiv (LinearEquiv.refl R N) u.toLinearEquiv]
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (show (t-j).toNat < r-j.toNat+1 by omega))
      (hd _ (by omega))
  · intro g hg
    have e : emb.f r = (r : ℤ) := rfl
    let u := K.extendXIso emb e
    apply (cancel_mono u.hom).mp
    rw [zero_comp]
    apply hr
    intro i
    have h' := hg i
    rw [HomologicalComplex.extendMap_f (T i) emb e,← Category.assoc,← Category.assoc] at h'
    exact (cancel_mono u.inv).mp (by rw [zero_comp]; exact h')

lemma tail_zero (hd : ∀ j : ℕ, 0 < j → (r : ℕ∞) ≤ N.depth (K.X j)) :
    Subsingleton ((singleFunctor _ (r : ℤ)).obj N ⟶ Q.obj (tail (K.extend emb) 0)) := by
  apply derived.{0,1,0} _ (0+1) N r
  intro j d hj hed
  have e : emb.f j.toNat = j := Int.toNat_of_nonneg (by omega)
  let u := tailIso (K.extend emb) 0 j (by omega) ≪≫ K.extendXIso emb e
  apply ModuleCat.subsingleton_ext_of_lt_depth
  rw [ModuleCat.depth_eq_of_linearEquiv (LinearEquiv.refl R N) u.toLinearEquiv]
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (show d < r by omega)) (hd _ (by omega))

lemma split_single {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    {A : C} {X : DerivedCategory C} {a : ℤ}
    {ι : Type*} (T : ι → (A ⟶ A))
    (hs : ∃ (s : Finset ι) (g : ι → (A ⟶ A)), ∑ i ∈ s, T i ≫ g i = 𝟙 _)
    (f : X ⟶ (singleFunctor C a).obj A)
    (h : ∀ i, f ≫ (singleFunctor C a).map (T i) = 0) : f = 0 := by
  obtain ⟨s,g,hg⟩ := hs
  conv_lhs => rw [← Category.comp_id f,← (singleFunctor C a).map_id,← hg]
  simp only [Functor.map_sum,Functor.map_comp,Preadditive.comp_sum,
    ← Category.assoc,h,zero_comp,Finset.sum_const_zero]

theorem split_nat
    (hd : ∀ j : ℕ, 0 < j → (r : ℕ∞) ≤ N.depth (K.X j))
    {κ : Type} [Fintype κ] (p : κ → ι) (u : κ → (K.X 0 ⟶ K.X 0))
    (hs : ∑ i, (T (p i)).f 0 ≫ u i = 𝟙 _)
    (f : (singleFunctor _ (r : ℤ)).obj N ⟶ image K)
    (h : ∀ i, f ≫ imageMap (T i) = 0) : f = 0 := by
  change (singleFunctor _ (r : ℤ)).obj N ⟶ Q.obj (K.extend emb) at f
  apply bottom_inj (K.extend emb) 0 N r (tail_zero K N r hd) f
  have e : emb.f 0 = 0 := rfl
  let w := K.extendXIso emb e
  let g (i) := HomologicalComplex.extendMap (T i) emb
  have he (i) : (g i).f 0 = w.hom ≫ (T i).f 0 ≫ w.inv :=
    HomologicalComplex.extendMap_f _ _ e
  apply split_single (a := 0) (fun i => (g (p i)).f 0)
  · refine ⟨Finset.univ,fun i => w.hom ≫ u i ≫ w.inv,?_⟩
    simp only [he,Category.assoc,Iso.inv_hom_id_assoc,
      ← Preadditive.comp_sum]
    simp only [← Category.assoc,← Preadditive.sum_comp,hs,
      Category.comp_id,Iso.hom_inv_id]
  · intro i
    rw [Category.assoc,← lower_comm_Q,← Category.assoc]
    have hz : f ≫ Q.map (g (p i)) = 0 := h _
    rw [hz,zero_comp]

end IsoComm.V19.Edge
