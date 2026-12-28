import Proof.V24TautOrigin
import Proof.V23Symmetric

/-!
# The normalized comparison is induced by chartwise pullback

The existing depth estimates imply uniqueness of extension from degree
zero. This turns the actual map of complexes into a quasi-isomorphism.
No acyclicity of the individual marked transforms is assumed.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 130000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}

open CategoryTheory DerivedCategory HomologicalComplex V19.Hyper IsoComm.V23.Symmetric
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem iso_iff {A : Type} [CommRing A] {K L : Hyper.Complex A} (f : K ⟶ L) :
    IsIso (imageMap f) ↔ QuasiIso f :=
  (isIso_Q_map_iff_quasiIso (ModuleCat.{0} A)
    (extendMap f ComplexShape.embeddingUpNat)).trans (quasiIso_extendMap_iff f _)

instance product_iso (n m : ℕ) : IsIso (imageMap (fromProduct n m)) :=
  (iso_iff _).mpr (fromProduct_quasiIso n m)

theorem canonical (n m : ℕ) [NeZero n] :
    imageMap (fromGraphs n m) =
      (Symmetric.iso n m).hom ≫ imageMap (fromProduct n m) := by
  have : (image (P n m)).IsLE m := le_cube (polyCube n m)
  rw [← cancel_mono (inv (imageMap (fromProduct n m))),Category.assoc,
    IsIso.hom_inv_id,Category.comp_id]
  apply Postnikov.faithful m (Symmetric.pg.separated m)
  change (homologyFunctor _ 0).map (_ ≫ _) = (homologyFunctor _ 0).map (Symmetric.iso n m).hom
  rw [Functor.map_comp,Symmetric.iso_zero,← cancel_mono
    ((homologyFunctor _ 0).map (imageMap (fromProduct n m))), Category.assoc,
    ← Functor.map_comp,IsIso.inv_hom_id,CategoryTheory.Functor.map_id,Category.comp_id]
  exact match_zero n m

theorem total_quasiIso (n m : ℕ) [NeZero n] : QuasiIso (fromGraphs n m) := by
  rw [← iso_iff,canonical]
  infer_instance

end IsoComm.V23.Taut
