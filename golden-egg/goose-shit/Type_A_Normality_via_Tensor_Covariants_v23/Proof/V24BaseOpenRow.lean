import Proof.V24BaseOpenDiagonal

/-!
# The row of diagonal restrictions

There is one quotient map for each ordering. The projection from
degree one uses the cell with active slot k and restricts the marked
value to zᵢ. On this cell the surviving labels are injective, so the
entry at a given input word is precisely the corresponding ordering
coefficient. No sum over other orderings occurs.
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

def start (n m : ℕ) : Raw n m ≃ₗ[R n m] term n m 0 :=
  LinearEquiv.ofBijective (covStart n m) ⟨covStart_inj _ _,covStart_surj _ _⟩

def diff (n m : ℕ) := ((covCube n m).d 0).comp (start n m).toLinearMap

lemma active_component (F : Raw n m) (l : Fin m) :
    diff n m F (oneIndex l) = pack n {l} F := by
  change (covCube n m).d 0 (covStart n m F) (oneIndex l) = _
  rw [d_single]
  rfl

variable (k : Fin m) (i : Fin n)

abbrev IdealRow := Orderings m → diag k i
abbrev ResidueRow := Orderings m → R n m ⧸ diag k i

def inclusion : IdealRow k i →ₗ[R n m] Raw n m :=
  LinearMap.pi fun σ => (diag k i).subtype.comp (LinearMap.proj σ)

def quotient : Raw n m →ₗ[R n m] ResidueRow k i :=
  LinearMap.pi fun σ => (diag k i).mkQ.comp (LinearMap.proj σ)

theorem quotient_apply (F : Raw n m) (σ : Orderings m) :
    quotient k i F σ = Ideal.Quotient.mk (diag k i) (F σ) := rfl

theorem quotient_single (σ τ : Orderings m) (a : R n m) :
    quotient k i (Pi.single σ a) τ =
      if τ = σ then Ideal.Quotient.mk (diag k i) a else 0 := by
  by_cases h : τ = σ <;> simp [quotient_apply,h]

theorem entry_for_ordering (F : Raw n m) (σ : Orderings m) :
    entry (label k i) (label k i ∘ σ) F = ev (label k i) (F σ) :=
  entry_at (label_injective k i) F σ

theorem inclusion_inj : Function.Injective (inclusion k i) :=
  fun _ _ e => funext (fun σ => Subtype.ext (congrFun e σ))

theorem quotient_surj : Function.Surjective (quotient k i) := by
  intro y
  choose F hF using fun σ => Ideal.Quotient.mk_surjective (y σ)
  exact ⟨F,funext hF⟩

theorem row_exact : Function.Exact (inclusion k i) (quotient k i) := by
  intro F
  constructor
  · intro h
    refine ⟨fun σ => ⟨F σ,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩,rfl⟩
    exact congrFun h σ
  · rintro ⟨G,rfl⟩
    exact funext fun σ => Ideal.Quotient.eq_zero_iff_mem.mpr (G σ).property

def active : Face n {k} →ₗ[R n m] ResidueRow k i :=
  (rel n {k}).liftQ (quotient k i) (by
    intro F hF
    exact LinearMap.mem_ker.mpr (funext fun σ =>
      Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_diag k i).mpr ((rel_single.mp hF) σ i))))

theorem active_pack (F : Raw n m) : active k i (pack n {k} F) = quotient k i F := rfl

def readOne : term n m 1 →ₗ[R n m] ResidueRow k i :=
  (active k i).comp (LinearMap.proj (oneIndex k))

theorem readOne_diff (F : Raw n m) : readOne k i (diff n m F) = quotient k i F := by
  change active k i (diff n m F (oneIndex k)) = _
  rw [active_component,active_pack]

theorem readOne_surj : Function.Surjective (readOne k i) := by
  intro y
  obtain ⟨F,rfl⟩ := quotient_surj k i y
  exact ⟨_,readOne_diff k i F⟩


end IsoComm.V23.BaseOpen
