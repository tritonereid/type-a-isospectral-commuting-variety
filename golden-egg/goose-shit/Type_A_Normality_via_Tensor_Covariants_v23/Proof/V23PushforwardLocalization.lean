import Proof.V23LocalizeHom

/-! # Detecting localization of cohomology by termwise localization

The map in the Čech calculation need not be the chosen localization functor.
The universal property identifies it with the canonical map of complexes.
-/
noncomputable section
namespace IsoComm.V23.Affine
open AlgebraicGeometry CategoryTheory HomologicalComplex PrimeSpectrum
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
variable {R : CommRingCat.{0}} (r : R)

lemma localization_square {A B C D : ModuleCat.{0} R}
    {f : A ⟶ B} {g : C ⟶ D} (u : A ≅ C) (v : B ≅ D)
    (sq : f ≫ v.hom = u.hom ≫ g) (hf : IsLocalizedModule.Away r f.hom) :
    IsLocalizedModule.Away r g.hom := by
  have h : g = u.inv ≫ f ≫ v.hom := by rw [sq, Iso.inv_hom_id_assoc]
  rw [h]
  have : IsLocalizedModule (.powers r) (f ≫ v.hom).hom :=
    IsLocalizedModule.of_linearEquiv _ f.hom v.toLinearEquiv
  exact IsLocalizedModule.of_linearEquiv_right _ (f ≫ v.hom).hom u.symm.toLinearEquiv

variable {K L : CochainComplex (ModuleCat.{0} R) ℕ}

theorem localization_homology (f : K ⟶ L)
    (h : ∀ j, IsLocalizedModule.Away r (f.f j).hom) (i : ℕ) :
    IsLocalizedModule.Away r (homologyMap f i).hom := by
  let T := ((localize r).mapHomologicalComplex _).obj K
  let u := toBasic r K
  have h' (j : ℕ) : IsLocalizedModule (.powers r) (u.f j).hom :=
    inferInstanceAs (IsLocalizedModule.Away r (tilde.toOpen (K.X j) (basicOpen r)).hom)
  have h'' (j : ℕ) : IsLocalizedModule (.powers r) (f.f j).hom := h j
  let v (j : ℕ) : T.X j ≅ L.X j :=
    (IsLocalizedModule.linearEquiv (.powers r) (u.f j).hom (f.f j).hom).toModuleIso
  have hv (j : ℕ) : u.f j ≫ (v j).hom = f.f j :=
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      IsLocalizedModule.linearEquiv_apply (.powers r) (u.f j).hom (f.f j).hom x)
  let e : T ≅ L := HomologicalComplex.Hom.isoOfComponents v (by
    intro j k _
    apply ModuleCat.hom_ext
    apply IsLocalizedModule.linearMap_ext (.powers r) (u.f j).hom (f.f k).hom
    symm
    change (u.f j ≫ T.d j k ≫ (v k).hom).hom = (u.f j ≫ (v j).hom ≫ L.d j k).hom
    rw [← Category.assoc, u.comm j k, Category.assoc, hv,
      ← Category.assoc, hv, f.comm])
  have he : u ≫ e.hom = f := by ext j : 1; exact hv j
  apply localization_square r (Iso.refl _) (homologyMapIso e i)
    (f := homologyMap u i) _ (loc_cohomology r K i)
  change homologyMap u i ≫ homologyMap e.hom i = 𝟙 _ ≫ homologyMap f i
  rw [← homologyMap_comp, he, Category.id_comp]

end IsoComm.V23.Affine
