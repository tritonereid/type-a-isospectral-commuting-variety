import Proof.V19CxBalanceNatural

/-!
# The comparison between the two resolutions intertwines all morphisms
-/

noncomputable section
namespace IsoComm.V19.Cech.Balance
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex CochainComplex.HomComplex
open scoped Classical
universe u v
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (R : Type) [CommRing R] [Linear R C]
variable {K L M N : CochainComplex C ℤ}


lemma post_comp (K : CochainComplex C ℤ) (f : L ⟶ M) (g : M ⟶ N) :
    post R K (f ≫ g) = post R K f ≫ post R K g := by
  ext i x : 3
  change x.comp (Cochain.ofHom (f ≫ g)) (add_zero i) =
    (x.comp (Cochain.ofHom f) (add_zero i)).comp (Cochain.ofHom g) (add_zero i)
  rw [Cochain.ofHom_comp,Cochain.comp_assoc_of_second_is_zero_cochain]

lemma pre_post (f : L ⟶ M) (g : K ⟶ N) :
    CommSq (post R N f) (pre R L g) (pre R M g) (post R K f) := by
  constructor
  ext i x : 3
  exact (Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom g) x
    (Cochain.ofHom f) (add_zero i)).symm

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable {X Y Z : C} {I : InjectiveResolution Y} {J : InjectiveResolution Z} {f : Y ⟶ Z}

theorem balanced_natural (P : ProjectiveResolution X) (φ : InjectiveResolution.Hom I J f) :
    CommSq (Q.map (extendMap (projMap R P.complex f) ComplexShape.embeddingUpNat))
      (balanced R P I).hom (balanced R P J).hom
      (Q.map ((((linearCoyoneda R C).obj (Opposite.op X)).mapHomologicalComplex _).map φ.hom')) := by
  have a := Q.map_commSq (CommSq.mk (extend_natural R P.complex f))
  have b : CommSq (post R P.cochainComplex ((CochainComplex.singleFunctor C 0).map f))
      (post R P.cochainComplex I.ι') (post R P.cochainComplex J.ι')
      (post R P.cochainComplex φ.hom') := by
    constructor
    rw [← post_comp,← post_comp,φ.ι'_comp_hom']
  have c := Q.map_commSq (pre_post R φ.hom' P.π')
  have d := Q.map_commSq (CommSq.mk (fromSingle_natural R X φ.hom'))
  exact a.vert_comp ((Q.map_commSq b).vert_comp
    ((CommSq.vert_inv (g:=asIso (Q.map (pre R I.cochainComplex P.π')))
      (h:=asIso (Q.map (pre R J.cochainComplex P.π'))) c).vert_comp
      (CommSq.vert_inv (g:=Q.mapIso (fromSingle R X I.cochainComplex))
        (h:=Q.mapIso (fromSingle R X J.cochainComplex)) d)))

end IsoComm.V19.Cech.Balance

