import Proof.V24BaseOpenCompare

/-!
# The actual kernel resolution of a two-term quotient complex

The unique nonzero component of the augmentation is the specified
monomorphism into the module in degree zero.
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
open HomologicalComplex

variable {D : Type 1} [Category.{0} D] [Abelian D]

abbrev derive : CochainComplex D ℕ ⥤ DerivedCategory D :=
  ComplexShape.embeddingUpNat.extendFunctor D ⋙ Q

variable (S : ShortComplex D)

def augmentation : (CochainComplex.single₀ D).obj S.X₁ ⟶ two S.g :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨S.f,by rw [two_d]; exact S.zero⟩

lemma augmentation_zero : (augmentation S).f 0 = S.f :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

theorem augmentation_quasi (h : S.ShortExact) : QuasiIso (augmentation S) := by
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).mpr ⟨h.exact,h.mono_f⟩
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [augmentation_zero]) (by simp [two_d])
    all_goals rfl
  | succ d =>
    rw [quasiIsoAt_iff_exactAt]
    · cases d with
      | zero =>
        apply ((two S.g).exactAt_iff' 0 1 2 ((ComplexShape.up ℕ).prev_eq' rfl)
          ((ComplexShape.up ℕ).next_eq' rfl)).mpr
        apply (((two S.g).sc' 0 1 2).exact_iff_epi ((isZero_zero D).eq_of_tgt _ _)).mpr
        change Epi ((two S.g).d 0 1)
        rw [two_d]
        exact h.epi_g
      | succ j => exact HomologicalComplex.ExactAt.of_isZero (isZero_zero D)
    · exact CochainComplex.exactAt_succ_single_obj _ _

def resolve (h : S.ShortExact) :
    (singleFunctor D 0).obj S.X₁ ≅ derive.obj (two S.g) := by
  have : IsIso (derive.map (augmentation S)) :=
    (isIso_Q_map_iff_quasiIso D (extendMap (augmentation S) ComplexShape.embeddingUpNat)).mpr
      ((quasiIso_extendMap_iff _ _).mpr (augmentation_quasi S h))
  exact Q.mapIso (extendSingleIso ComplexShape.embeddingUpNat S.X₁ 0 0 rfl).symm ≪≫
    asIso (derive.map (augmentation S))


end IsoComm.V23.BaseOpen
