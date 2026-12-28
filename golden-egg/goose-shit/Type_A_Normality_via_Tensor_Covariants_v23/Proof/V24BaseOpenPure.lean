import Proof.V24BaseOpenLocalOperator

/-!
# The equivariant base comparison on the first open

Both restrictions are concentrated in degree zero. Take the canonical
one-term presentations and insert the degree-zero isomorphism. This
comparison is uniquely characterized by the ordering coordinates.
-/

noncomputable section
namespace IsoComm.V23.BaseOpen
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000
open AlgebraicGeometry Scheme.Modules
open V19 V19.Cx V19.Hilb V19.Hilb.Incidence
open V19.Hilb.Compare Coloring
variable {n m : ℕ}
open V19.Hyper V19.Hilb.External Sheaves
open V19.Postnikov

section
variable {D : Type 1} [Category.{0} D] [Abelian D]
variable {X Y : DerivedCategory D} [X.IsGE 0] [X.IsLE 0] [Y.IsGE 0] [Y.IsLE 0]

def liftZero (e : (homologyFunctor D 0).obj X ≅ (homologyFunctor D 0).obj Y) : X ≅ Y :=
  pureIso 0 X ≪≫ (singleFunctor D 0).mapIso e ≪≫ (pureIso 0 Y).symm

lemma liftZero_homology (e : (homologyFunctor D 0).obj X ≅ (homologyFunctor D 0).obj Y) :
    (homologyFunctor D 0).map (liftZero e).hom = e.hom := by
  let H := homologyFunctor D 0
  let ε := singleFunctorCompHomologyFunctorIso D 0
  have he : H.map ((singleFunctor D 0).map e.hom) ≫ ε.hom.app (H.obj Y) =
      ε.hom.app (H.obj X) ≫ e.hom := ε.hom.naturality e.hom
  have hy : H.map (pureIso 0 Y).inv = ε.hom.app (H.obj Y) := by
    rw [← cancel_epi (H.map (pureIso 0 Y).hom), ← H.map_comp, Iso.hom_inv_id,H.map_id]
    exact (pureIso_homology 0 Y).symm
  change H.map _ = _
  rw [liftZero,Iso.trans_hom,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,
    H.map_comp,H.map_comp,hy,he,← Category.assoc]
  exact (congrArg (· ≫ e.hom) (pureIso_homology 0 X)).trans (Category.id_comp _)

end

variable (U : (Parts.space n m).Opens) (h : U ≤ region n m)

def baseMap (h : U ≤ region n m) : cov U ≅ geometric U :=
  letI := upper U (h.trans region_charts)
  letI := direct_nonnegative U
  letI := direct_upper U h
  liftZero (X:=cov U) (Y:=geometric U) (baseZero U)

theorem baseMap_homology :
    (homologyFunctor _ 0).map (baseMap U h).hom = (baseZero U).hom := by
  have := upper U (h.trans region_charts)
  have := direct_nonnegative U
  have := direct_upper U h
  exact liftZero_homology (X:=cov U) (Y:=geometric U) (baseZero U)

theorem baseMap_equivariant (a : Compare.Action n m) :
    opC U a ≫ (baseMap U h).hom = (baseMap U h).hom ≫ opG U a := by
  have := upper U (h.trans region_charts)
  have := direct_nonnegative U
  have := direct_upper U h
  apply (pure_bijective 0 (cov U) (geometric U)).1
  change (homologyFunctor _ 0).map _ = (homologyFunctor _ 0).map _
  rw [Functor.map_comp,Functor.map_comp,baseMap_homology,baseZero_equivariant]

theorem baseMap_coordinates :
    (homologyFunctor _ 0).map (baseMap U h).hom ≫ (geoZero U).hom = (zeroIso U).hom := by
  rw [baseMap_homology,baseZero_coordinates]

theorem baseMap_unique {f : cov U ⟶ geometric U}
    (hf : (homologyFunctor _ 0).map f ≫ (geoZero U).hom = (zeroIso U).hom) :
    f = (baseMap U h).hom := by
  have := upper U (h.trans region_charts)
  have := direct_nonnegative U
  have := direct_upper U h
  apply (pure_bijective 0 (cov U) (geometric U)).1
  exact (cancel_mono (geoZero U).hom).mp (hf.trans (baseMap_coordinates U h).symm)


end IsoComm.V23.BaseOpen
