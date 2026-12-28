import Proof.V19CxBalanceMap

/-!
# Balanced derived Hom by the K-projective and K-injective lifting criteria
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


open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

lemma isoQh (f : M ⟶ K) [QuasiIso f] : IsIso (Qh.map ((q C).map f)) := by
  apply IsIso.of_isIso_fac_right (quotientCompQhIso_hom_naturality f)

lemma pre_bijective (L : CochainComplex C ℤ) [L.IsKInjective] (f : M ⟶ K)
    [QuasiIso f] (n : ℤ) :
    Function.Bijective (fun z : Homot K L n => (q C).map f ≫ z) := by
  let := isoQh f
  rw [← Function.Bijective.of_comp_iff' (IsKInjective.Qh_map_bijective ((q C).obj M) (L⟦n⟧))]
  convert! (Iso.homCongr (asIso (Qh.map ((q C).map f))).symm
    (Iso.refl (Qh.obj ((q C).obj (L⟦n⟧))))).bijective.comp
    (IsKInjective.Qh_map_bijective ((q C).obj K) (L⟦n⟧)) using 1
  funext z
  simp

lemma post_bijective (K : CochainComplex C ℤ) [K.IsKProjective] (f : L ⟶ N)
    [QuasiIso f] (n : ℤ) :
    Function.Bijective (fun z : Homot K L n => z ≫ (q C).map (f⟦n⟧')) := by
  let := isoQh (f⟦n⟧')
  rw [← Function.Bijective.of_comp_iff' (IsKProjective.Qh_map_bijective K ((q C).obj (N⟦n⟧)))]
  convert! (Iso.homCongr (Iso.refl (Qh.obj ((q C).obj K)))
    (asIso (Qh.map ((q C).map (f⟦n⟧'))))).bijective.comp
    (IsKProjective.Qh_map_bijective K ((q C).obj (L⟦n⟧))) using 1
  funext z
  simp

instance pre_quasi (L : CochainComplex C ℤ) [L.IsKInjective] (f : M ⟶ K)
    [QuasiIso f] : QuasiIso (pre R L f) := by
  refine criterion R _ _ (pre_bijective L f) (fun _ x => x.precomp f) (fun _ _ => rfl) ?_
  intro n x
  rw [Cocycle.equivHomShift_symm_precomp,Functor.map_comp]

instance post_quasi (K : CochainComplex C ℤ) [K.IsKProjective] (f : L ⟶ N)
    [QuasiIso f] : QuasiIso (post R K f) := by
  refine criterion R _ _ (post_bijective K f) (fun _ x => x.postcomp f) (fun _ _ => rfl) ?_
  intro n x
  rw [Cocycle.equivHomShift_symm_postcomp,Functor.map_comp]

end IsoComm.V19.Cech.Balance

