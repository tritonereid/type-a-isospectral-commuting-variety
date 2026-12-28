import Proof.V24BaseOpenTorsion

/-!
# Coefficient sheaves, freeness and torsion-freeness

The ordering-indexed family of regular functions gives the free
module sheaf on the set of orderings. In degree zero the actual
cohomology sheaf is a subsheaf of this free sheaf on every open.
Its stalks have no torsion for the full geometric local ring.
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

section
variable {A : CommRingCat.{0}} (I : Type) [Finite I] (V : (Spec A).Opens)

def freeIso :
    (on V).obj (ModuleCat.of A (I → A)) ≅
      SheafOfModules.free (R := V.toScheme.ringCatSheaf) I := by
  let e := Finsupp.linearEquivFunOnFinite A A I
  have : PreservesColimitsOfSize.{0,0} (restrictFunctor V.ι) := inferInstance
  exact (on V).mapIso e.symm.toModuleIso ≪≫
    (restrictFunctor V.ι).mapIso (tildeFinsupp (R:=A) I) ≪≫
    (SheafOfModules.mapFreeIso (restrictFunctor V.ι) I (restrictUnitIso V.ι).symm).symm

end

variable (U : (Parts.space n m).Opens)

abbrev free := SheafOfModules.free (R:=U.toScheme.ringCatSheaf) (Orderings m)

def freeRows : raw U ≅ free U := freeIso (A:=Sheaves.ring n m) (Orderings m) U

theorem union_torsion_free : TorsionFree (unionRows U) := by
  let M := ModuleCat.of (R n m) (V n m)
  have : IsDomain (Sheaves.ring n m) := inferInstanceAs (IsDomain (R n m))
  have : Module.IsTorsionFree (Sheaves.ring n m) M :=
    inferInstanceAs (Module.IsTorsionFree (R n m) (Orderings m → unionIdeal n m))
  exact on_torsion_free (A:=Sheaves.ring n m) M U

theorem torsion_free : TorsionFree (HC U 0) :=
  transfer (zeroIso U) (union_torsion_free U)

def embed : HC U 0 ⟶ free U :=
  (zeroIso U).hom ≫ unionMap U ≫ (freeRows U).hom

instance union_mono : Mono (unionMap U) := by
  have : Mono (ModuleCat.ofHom (component n m)) :=
    (ModuleCat.mono_iff_injective _).mpr (component_inj n m)
  exact (restrictTo U).map_mono (ModuleCat.ofHom (component n m))

instance embed_mono : Mono (embed U) := by unfold embed; infer_instance

def clearH (h : U ≤ clear n m) : HC U 0 ≅ free U :=
  letI := union_iso U h
  zeroIso U ≪≫ asIso (unionMap U) ≪≫ freeRows U

def isolatedH (k : Fin m) (i : Fin n) (h : U ≤ isolated k i) : HC U 0 ≅ ideals k i U :=
  letI := ideal_iso k i U h
  zeroIso U ≪≫ asIso (idealMap k i U)

theorem clear_embedding (h : U ≤ clear n m) : (clearH U h).hom = embed U := rfl

theorem ideal_embedding (k : Fin m) (i : Fin n) :
    idealMap k i U ≫ (restrictedRows k i U).f = unionMap U := by
  change (restrictTo U).map (ModuleCat.ofHom (toIdeal k i)) ≫
    (restrictTo U).map (ModuleCat.ofHom (inclusion k i)) = _
  rw [← Functor.map_comp]
  rfl

theorem isolated_embedding (k : Fin m) (i : Fin n) (h : U ≤ isolated k i) :
    (isolatedH U k i h).hom ≫ (restrictedRows k i U).f ≫ (freeRows U).hom = embed U := by
  change ((zeroIso U).hom ≫ idealMap k i U) ≫ _ ≫ _ = _
  rw [Category.assoc, ← Category.assoc (idealMap k i U), ideal_embedding]
  rfl


end IsoComm.V23.BaseOpen
