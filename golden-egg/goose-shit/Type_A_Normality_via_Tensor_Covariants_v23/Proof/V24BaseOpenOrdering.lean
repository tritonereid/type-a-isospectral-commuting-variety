import Proof.V24BaseOpenModels

/-!
# The omitted basis label on the marked cell

The basis vectors at the m-1 unmarked slots determine the ordering
uniquely. If the ordering is σ, their labels are σ⁻¹(l), and the
unused label is σ⁻¹(k). These conventions give the diagonal quotient
matrix with one copy for each ordering.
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

variable (k : Fin m)

abbrev PartialLabels := {l : Fin m // l ≠ k} ↪ Fin m

def remaining (σ : Orderings m) : PartialLabels k :=
  ⟨fun l => σ.symm l.val,fun _ _ e => Subtype.ext (σ.symm.injective e)⟩

lemma remaining_inj : Function.Injective (remaining k) := by
  intro σ τ he
  have h (l : Fin m) (hl : l ≠ k) : σ.symm l = τ.symm l :=
    DFunLike.congr_fun he ⟨l,hl⟩
  suffices hστ : σ.symm = τ.symm from congrArg Equiv.symm hστ
  apply Equiv.ext
  intro l
  by_cases hl : l = k
  · subst l
    obtain ⟨j,hj⟩ := τ.symm.surjective (σ.symm k)
    by_cases e : j = k
    · subst j
      exact hj.symm
    exact (e (σ.symm.injective ((h j e).trans hj))).elim
  exact h l hl

lemma remaining_surj : Function.Surjective (remaining k) := by
  intro F
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair Subtype.val F
    Subtype.val_injective F.injective
  refine ⟨σ.symm,?_⟩
  exact Function.Embedding.ext hσ

def labels : Orderings m ≃ PartialLabels k :=
  Equiv.ofBijective (remaining k) ⟨remaining_inj k,remaining_surj k⟩

def complete (F : PartialLabels k) := (labels k).symm F

theorem determines (F : PartialLabels k) : ∃! σ : Orderings m, remaining k σ = F :=
  ⟨complete k F,(labels k).apply_symm_apply F,
    fun _ h => (remaining_inj k) (h.trans ((labels k).apply_symm_apply F).symm)⟩

theorem missing (F : PartialLabels k) (u : Fin m) :
    u ∉ Set.range F ↔ u = (complete k F).symm k := by
  obtain ⟨σ,rfl⟩ := remaining_surj k F
  have e : complete k (remaining k σ) = σ := (labels k).symm_apply_apply σ
  rw [e]
  constructor
  · intro hu
    obtain ⟨l,rfl⟩ := σ.symm.surjective u
    by_contra he
    exact hu ⟨⟨l,fun hl => he (congrArg σ.symm hl)⟩,rfl⟩
  · rintro rfl ⟨l,hl⟩
    exact l.property (σ.symm.injective hl)

theorem diagonal_matrix (i : Fin n) (F G : PartialLabels k) (a : R n m) :
    readOne k i (diff n m (Pi.single (complete k F) a)) (complete k G) =
      if G = F then Ideal.Quotient.mk (diag k i) a else 0 := by
  rw [readOne_diff,quotient_single]
  simp only [complete,EmbeddingLike.apply_eq_iff_eq]


end IsoComm.V23.BaseOpen
