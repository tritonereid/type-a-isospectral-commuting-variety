import Proof.V19DepthPostPure

/-! # The cohomology description of the obstruction group

If the upper bound for the source meets the lower bound for the target
in a single degree, the functor of cohomology in that degree induces
a bijection on morphisms. Both objects may have many other nonzero
cohomology sheaves.
-/

noncomputable section
namespace IsoComm.V23.Edge
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory V19.Postnikov
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{max u v} C]
variable (X Y : DerivedCategory C) (n : ℤ)

lemma cohom_bijective [X.IsLE n] [Y.IsGE n] :
    Function.Bijective (fun f : X ⟶ Y => (homologyFunctor C n).map f) := by
  have h := cohom_high (n-1) n X (by omega)
  let e := asIso ((homologyFunctor C n).map (projection (n-1) X))
  have : ((high (n-1)).obj X).IsGE n := TStructure.t.isGE_truncGT_obj _ _ _ (by omega)
  have : ((high (n-1)).obj X).IsLE n := by
    refine (isLE_iff _ _).mpr (fun i hi => ?_)
    have := cohom_high (n-1) i X (by omega)
    exact (isZero_of_isLE X n i hi).of_iso (asIso
      ((homologyFunctor C i).map (projection (n-1) X))).symm
  have b := base_bijective n ((high (n-1)).obj X) Y
  constructor
  · intro f g he
    obtain ⟨u,hu⟩ := TStructure.t.descTruncGT_aux f (n-1) n (by omega)
    obtain ⟨v,hv⟩ := TStructure.t.descTruncGT_aux g (n-1) n (by omega)
    change (homologyFunctor C n).map f = (homologyFunctor C n).map g at he
    rw [hu,hv,Functor.map_comp,Functor.map_comp,cancel_epi] at he
    rw [hu,hv,b.1 he]
  · intro a
    obtain ⟨u,hu⟩ := b.2 (e.inv ≫ a)
    refine ⟨projection (n-1) X ≫ u,?_⟩
    change (homologyFunctor C n).map u = _ at hu
    change (homologyFunctor C n).map _ = _
    rw [Functor.map_comp,hu]
    exact e.hom_inv_id_assoc a

def cohomology [X.IsLE n] [Y.IsGE n] :
    (X ⟶ Y) ≃+ ((homologyFunctor C n).obj X ⟶ (homologyFunctor C n).obj Y) :=
  AddEquiv.ofBijective (homologyFunctor C n).mapAddHom (cohom_bijective X Y n)

end IsoComm.V23.Edge
