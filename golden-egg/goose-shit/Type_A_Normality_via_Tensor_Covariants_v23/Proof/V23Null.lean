import Proof.V23Torsion
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-! # Boundaries detected by tests from infinitesimal neighborhoods -/

noncomputable section
namespace IsoComm.V23.Support
open CategoryTheory CategoryTheory.Limits DerivedCategory
open V19 V19.Hyper HomologicalComplex
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 490000
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R] (J : Ideal R)
  (K : CochainComplex (ModuleCat.{0} R) ℤ) [K.IsKInjective] (a : ℤ)

lemma null_of_zero {L : CochainComplex (ModuleCat.{0} R) ℤ} (f : L ⟶ K)
    (h : Q.map f = 0) : Nonempty (Homotopy f 0) := by
  refine ⟨HomotopyCategory.homotopyOfEq f _ ?_⟩
  apply (CochainComplex.IsKInjective.Qh_map_bijective _ K).injective
  rw [← cancel_mono ((quotientCompQhIso _).hom.app K),
    quotientCompQhIso_hom_naturality,quotientCompQhIso_hom_naturality,h,Q.map_zero]

lemma boundary {M N : ModuleCat.{0} R} (u : N ⟶ M)
    (f : V19.Hyper.single a M ⟶ K) (h : (singleFunctor _ a).map u ≫ Q.map f = 0) :
    ∃ g : N ⟶ K.X (a-1), g ≫ K.d (a-1) a =
      u ≫ (singleObjXSelf (.up ℤ) a M).inv ≫ f.f a := by
  rw [← Q_map_single_map,← Q.map_comp] at h
  obtain ⟨H⟩ := null_of_zero K _ h
  have hh := H.comm a
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel a (a+1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (a-1) a by simp)] at hh
  simp only [single_obj_d,zero_comp,zero_add,zero_f,add_zero,comp_f,
    single_map_f_self,Category.assoc] at hh
  refine ⟨(singleObjXSelf _ a N).inv ≫ H.hom a (a-1),?_⟩
  rw [Category.assoc,← hh,Iso.inv_hom_id_assoc]

theorem dies (hz : IsZero (localH J a (Q.obj K))) {k : Ix}
    (x : thick J k ⟶ K.X a) (hx : x ≫ K.d a (a+1) = 0) :
    ∃ (l : Ix) (u : k ⟶ l) (g : thick J l ⟶ K.X (a-1)),
      g ≫ K.d (a-1) a = cover J u ≫ x := by
  let f : V19.Hyper.single a (thick J k) ⟶ K :=
    mkHomFromSingle x (by intro i hi; change a + 1 = i at hi;subst i;exact hx)
  obtain ⟨l,u,h⟩ := eventual_zero J a (Q.obj K) hz k (Q.map f)
  obtain ⟨g,hg⟩ := boundary K a (cover J u) f h
  exact ⟨l,u,g,by simpa only [f,mkHomFromSingle_f,Iso.inv_hom_id_assoc] using hg⟩

end IsoComm.V23.Support
