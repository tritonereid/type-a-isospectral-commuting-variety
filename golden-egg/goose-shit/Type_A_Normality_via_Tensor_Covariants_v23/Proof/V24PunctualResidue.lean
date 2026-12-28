import Proof.V24PunctualProduct

/-! # Base change of the scheme-theoretic fiber at an arbitrary prime

We use the scheme residue field for the structural map and the
algebraic residue field for the extension. Their canonical comparison
identifies the resulting pullback with the fiber of the ordered tuple.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Hilb.Frame
open scoped Classical
set_option synthInstance.maxHeartbeats 20000
set_option maxHeartbeats 150000
variable {k : Type} [Field k]
variable {n m : ℕ} (P : PrimeSpectrum (R n m)) (K : Type) [Field K]
    [Algebra P.asIdeal.ResidueField K]

abbrev extendResidue :
    Global.aff K ⟶ Spec ((Global.aff (R n m)).residueField P) :=
  structureK P.asIdeal.ResidueField K ≫
    Spec.map (Scheme.Spec.residueFieldIso (.of (R n m)) P).hom

/-- Base change of the scheme-theoretic fiber to an extension of κ(P). -/
abbrev extendedFiber : Scheme.{0} :=
  pullback (extendResidue P K) ((Glued.pr₂ n m).fiberToSpecResidueField P)

/-- The reduced geometric fiber over K, in the category of K-schemes. -/
abbrev geometricFiber : OverK K :=
  fiberOver (extendResidue P K) ((Glued.pr₂ n m).fiberToSpecResidueField P)

variable [Algebra ℂ K] [IsScalarTower ℂ P.asIdeal.ResidueField K]

def pointAt : R n m →ₐ[ℂ] K :=
  (IsScalarTower.toAlgHom ℂ P.asIdeal.ResidueField K).comp
    (IsScalarTower.toAlgHom ℂ (R n m) P.asIdeal.ResidueField)

lemma extendResidue_comp :
    extendResidue P K ≫ (Global.aff (R n m)).fromSpecResidueField P =
      Global.contramap (pointAt P K) := by
  rw [extendResidue,Category.assoc,
    ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of (R n m)) P,
    ← Category.assoc (Spec.map (Scheme.Spec.residueFieldIso (.of (R n m)) P).hom),
    ← Spec.map_comp (Scheme.Spec.residueFieldIso (.of (R n m)) P).inv,
    Iso.inv_hom_id,Spec.map_id,Category.id_comp,
    structureK,← Spec.map_comp]
  rfl

/-- The reduction of the base-changed scheme fiber agrees with the
reduced direct fiber, over the specified extension field. -/
def geometricFiberIso : geometricFiber P K ≅ reduced (pointAt P K) :=
  fiberAlongSnd (extendResidue P K) (Glued.pr₂ n m)
    ((Global.aff (R n m)).fromSpecResidueField P) ≪≫
      fiberCongr (extendResidue_comp P K) rfl

theorem extended_dimension :
    topologicalKrullDim (extendedFiber P K) =
      (↑(m - Fintype.card (Set.range (tuple (pointAt P K)))) : WithBot ℕ∞) := by
  let e := (Over.forget _).mapIso (geometricFiberIso P K)
  exact (Glued.dimension_reduction _).symm.trans
    ((IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans
      (dimension_support _))

def geometricSplit [IsAlgClosed K] :
    geometricFiber P K ≅ ∏ᶜ supportFactors (tuple (pointAt P K)) :=
  geometricFiberIso P K ≪≫ splitSupport _

end IsoComm.V19.Hilb.Punctual
