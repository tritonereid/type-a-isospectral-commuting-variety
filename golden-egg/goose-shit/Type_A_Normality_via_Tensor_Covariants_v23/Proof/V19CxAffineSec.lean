import Proof.V19CxSections

/-! Compatibility of section modules with affine chart coordinates. -/

noncomputable section

namespace IsoComm.V19.Cech.Direct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

variable {X : Scheme.{0}} {t d : ℕ}

variable {U V W : X.Opens} (M : X.Modules) (h : IsAffineOpen U)

set_option backward.isDefEq.respectTransparency false in
private lemma scalar (Z : (Spec Γ(X, U)).Opens) (k : h.fromSpec ''ᵁ Z ≤ U) (r : Γ(X, U)) :
    (h.fromSpec.appIso Z).inv (((Spec Γ(X, U)).presheaf.map Z.leTop.op)
      ((Scheme.ΓSpecIso Γ(X, U)).inv r)) = ringRes k r := by
  have e : X.presheaf.map (homOfLE k).op ≫ (h.fromSpec.appIso Z).hom =
      (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec Γ(X, U)).presheaf.map Z.leTop.op := by
    rw [Scheme.Hom.appIso_hom',Scheme.Hom.appLE,← Category.assoc,
      Scheme.Hom.naturality,h.fromSpec_app_self]
    simp only [Category.assoc,← CategoryTheory.Functor.map_comp]
    rfl
  have e' := congrArg (· ≫ (h.fromSpec.appIso Z).inv) e
  rw [Category.assoc,Iso.hom_inv_id,Category.comp_id] at e'
  exact congr($(e'.symm).hom r)

abbrev inner (h : IsAffineOpen U) (Z : (Spec Γ(X, U)).Opens) :
    h.fromSpec ''ᵁ Z ≤ U := by
  refine le_trans (b:=h.fromSpec.opensRange) ?_ h.opensRange_fromSpec.le
  exact Set.image_subset_range _ _

/-- Affine restriction in the coefficient ring of the chart. -/
def fromChart (Z : (Spec Γ(X, U)).Opens) :
    Γ(M.restrict h.fromSpec, Z) →ₗ[Γ(X, U)] space M (ringRes (inner h Z)) where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' r x := by
    let y : Γ(M, h.fromSpec ''ᵁ Z) := x
    exact congrArg (fun s : Γ(X, h.fromSpec ''ᵁ Z) => s • y) (scalar h Z (inner h Z) r)

private theorem chartBijective (Z : (Spec Γ(X, U)).Opens) :
    Function.Bijective (fromChart M h Z) :=
  ⟨fun _ _ e => e,fun x => ⟨x,rfl⟩⟩

def inBase (k : W ≤ V) (p : V ≤ U) :
    space M (ringRes p) →ₗ[Γ(X, U)] space M (ringRes (k.trans p)) :=
  res M k (fun r => ringRes_ringRes p k r)

set_option maxHeartbeats 420000 in
private theorem chartLocal [M.IsQuasicoherent] (r : Γ(X, U)) :
    IsLocalizedModule.Away r (inBase M
      (Scheme.Hom.image_mono h.fromSpec (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top))
      (inner h ⊤)) := by
  let N := M.restrict h.fromSpec
  have e : IsLocalizing (modulesSpecToSheaf.obj N) :=
    (isIso_fromTildeΓ_iff_isLocalizing N).mp inferInstance
  let Z : (Spec Γ(X, U)).Opens := PrimeSpectrum.basicOpen r
  let f := ((modulesSpecToSheaf.obj N).obj.map Z.leTop.op).hom
  exact (IsLocalizedModule.comp_iff_of_bijective_right (.powers r)
    (fromChart M h ⊤) (chartBijective M h ⊤)).mp
      ((IsLocalizedModule.comp_iff_of_bijective_left (.powers r) (f:=f)
        (fromChart M h Z) (chartBijective M h _)).mpr (e r))

include h in
theorem inBase_local [M.IsQuasicoherent] (r : Γ(X, U)) :
    IsLocalizedModule.Away r (inBase M (X.basicOpen_le r) le_rfl) := by
  suffices aux : ∀ {Z Y : X.Opens} (k : Y ≤ Z) (p : Z ≤ U), Z = U → Y = X.basicOpen r →
      IsLocalizedModule.Away r (inBase M k p) →
      IsLocalizedModule.Away r (inBase M (X.basicOpen_le r) le_rfl) by
    have ht : h.fromSpec ''ᵁ ⊤ = U := by
      simp
    exact aux _ _ ht (h.fromSpec_image_basicOpen r)
      (chartLocal M h r)
  rintro Z Y k p e e' i
  subst Z Y
  exact i

end IsoComm.V19.Cech.Direct

