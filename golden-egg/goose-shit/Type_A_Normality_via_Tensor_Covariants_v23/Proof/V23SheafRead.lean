import Proof.V23Natural

/-! # Canonical global sections and scalar extension -/

noncomputable section
namespace IsoComm.V23.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open V19 V19.Hyper CategoryTheory.Functor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
attribute [local instance] HasDerivedCategory.standard
variable {R : CommRingCat.{0}}


variable {K L : Complex R}

def canonical (a : ℤ) (K : Complex R) :
    (homologyFunctor _ a).obj (image K) ≅
      moduleSpecΓFunctor.obj ((homologyFunctor _ a).obj (associated K)) :=
  tilde.toTildeΓNatIso.app _ ≪≫ moduleSpecΓFunctor.mapIso (transport a K).symm

/-- Apply cohomology followed by global sections, in the canonical
coordinates of the two affine complexes. -/
def read (a : ℤ) (f : associated K ⟶ associated L) :
    (homologyFunctor _ a).obj (image K) ⟶ (homologyFunctor _ a).obj (image L) :=
  (canonical a K).hom ≫ moduleSpecΓFunctor.map ((homologyFunctor _ a).map f) ≫
    (canonical a L).inv

theorem read_send (a : ℤ) (f : image K ⟶ image L) :
    read a (send f) = (homologyFunctor _ a).map f := by
  have eh : (transport a K).inv ≫ (homologyFunctor _ a).map (send f) ≫
      (transport a L).hom = tilde.map ((homologyFunctor _ a).map f) := by
    rw [transport_natural,Iso.inv_hom_id_assoc]
  have hg := congrArg (fun g => moduleSpecΓFunctor.map g) eh
  simp only [Functor.map_comp] at hg
  have hn := (tilde.toTildeΓNatIso (R := R)).hom.naturality ((homologyFunctor _ a).map f)
  unfold read canonical
  simp only [Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,Iso.symm_inv,Functor.mapIso_hom,
    Functor.mapIso_inv,Category.assoc]
  rw [← Category.assoc (moduleSpecΓFunctor.map ((homologyFunctor _ a).map (send f))),
    ← Category.assoc (moduleSpecΓFunctor.map (transport a K).inv),hg]
  erw [← Category.assoc,← hn]
  simp

def onChains (f : K ⟶ L) : sheafify K ⟶ sheafify L :=
  ((tilde.functor R).mapHomologicalComplex _).map
    (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)

theorem send_map (f : K ⟶ L) :
    send (imageMap f) = Q.map (onChains f) := by
  apply (cancel_epi (realizeIso K).hom).mp
  rw [send,Iso.hom_inv_id_assoc]
  exact (tilde.functor R).mapDerivedCategoryFactors_hom_naturality _

theorem send_comp {N : Complex R} (f : image K ⟶ image L) (g : image L ⟶ image N) :
    send (f ≫ g) = send f ≫ send g := by
  simp [send,Functor.map_comp,Category.assoc]

theorem intertwine (f : K ⟶ K) (g : L ⟶ L) (e : image K ≅ image L)
    (h : imageMap f ≫ e.hom = e.hom ≫ imageMap g) :
    Q.map (onChains f) ≫ (sendIso e).hom = (sendIso e).hom ≫ Q.map (onChains g) := by
  rw [← send_map,← send_map]
  change send (imageMap f) ≫ send e.hom = send e.hom ≫ send (imageMap g)
  rw [← send_comp,← send_comp,h]

end IsoComm.V23.Affine
