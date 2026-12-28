import Proof.V24BaseOpenRestriction

/-!
# A two-term cochain complex with specified differential

The component identifications in degrees zero and one, the
commutative square and the higher vanishings suffice to recover
the entire complex. The same construction covers a complex
concentrated in degree zero.
-/

noncomputable section
namespace IsoComm.V23.BaseOpen
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical ZeroObject
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000

variable {D : Type*} [Category* D] [Abelian D]

def twoObjects (A B : D) : ℕ → D
  | 0 => A
  | 1 => B
  | _ + 2 => 0

variable {A B : D}

def twoArrows (f : A ⟶ B) : ∀ d, twoObjects A B d ⟶ twoObjects A B (d+1)
  | 0 => f
  | _ + 1 => 0

def two (f : A ⟶ B) : CochainComplex D ℕ :=
  CochainComplex.of (twoObjects A B) (twoArrows f) (by
    intro d
    exact comp_zero)

lemma two_d (f : A ⟶ B) :
    (two f).d 0 1 = f := by
  change CochainComplex.of.d _ _ 0 (0+1 : ℕ) = _
  rw [CochainComplex.of_d]
  rfl

variable (K : CochainComplex D ℕ) (f : A ⟶ B)
    (e₀ : K.X 0 ≅ A) (e₁ : K.X 1 ≅ B)
    (hd : e₀.hom ≫ f = K.d 0 1 ≫ e₁.hom)
    (hz : ∀ d : ℕ, 1 < d → IsZero (K.X d))

def identifyAt : ∀ d, K.X d ≅ (two f).X d
  | 0 => e₀
  | 1 => e₁
  | d + 2 => (hz (d+2) (by omega)).isoZero

def identify : K ≅ two f :=
  HomologicalComplex.Hom.isoOfComponents (identifyAt K f e₀ e₁ hz) (by
    intro i j h
    change i + 1 = j at h
    subst j
    cases i with
    | zero =>
      change e₀.hom ≫ (two f).d 0 1 = _
      rw [two_d]
      exact hd
    | succ i => exact (isZero_zero D).eq_of_tgt _ _)

def identifyZero (h : ∀ d : ℕ, 0 < d → IsZero (K.X d)) :
    K ≅ two (0 : A ⟶ 0) :=
  identify K _ e₀ (h 1 (by decide)).isoZero ((isZero_zero D).eq_of_tgt _ _)
    (fun d h' => h d (by omega))


end IsoComm.V23.BaseOpen
