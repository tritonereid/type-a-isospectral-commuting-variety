import Proof.V24PageFirst
import Proof.V24PageTransport
import Proof.V24PageChange
import Proof.V24RingedLower

/-! # The spectral sequence of closed support on an open subscheme -/

noncomputable section
namespace IsoComm.V23.Page.Supports
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 110000

variable {R : CommRingCat.{0}} {Y W : Scheme.{0}} (j : Y ⟶ Spec R) [IsOpenImmersion j]
  (i : W ⟶ Y) [IsClosedImmersion i] (w : W)

/-- Restrict to the open and derive closed support in modules over the
inverse image ring, as in Definition 4.4. -/
abbrev derived :=
  (restrictFunctor j).rightDerivedFunctorPlus ⋙ Ringed.derived i ⋙ DerivedCategory.Plus.ι

/-- A stalk of the actual support sheaf, regarded over the ambient local ring. -/
abbrev read := Ringed.atPoint i w ⋙ localScalars j (i w)

abbrev H (a : ℤ) : DerivedCategory.Plus (Spec R).Modules ⥤
    ModuleCat.{0} (Localization.AtPrime (j (i w)).asIdeal) :=
  Ringed.onPart j i a ⋙ read j i w

abbrev M (b : ℤ) := DerivedCategory.Plus.singleFunctor (Spec R).Modules 0 ⋙ H j i w b

abbrev couple (K : CochainComplex (Spec R).Modules ℤ) :=
  Local.couple (derived j i) (read j i w) K

abbrev spectral (K : CochainComplex (Spec R).Modules ℤ) :
    CohomologicalSpectralSequence (ModuleCat.{0} (Localization.AtPrime (j (i w)).asIdeal)) 1 :=
  (couple j i w K).spectral

def first (K : CochainComplex (Spec R).Modules ℤ) (p b : ℤ) :
    ((spectral j i w K).page 1).X (p,b) ≅ (M j i w b).obj (K.X p) :=
  Local.first (derived j i) (read j i w) p b K

def initial (K : CochainComplex (Spec R).Modules ℤ) (p b a : ℤ) (h : p+b=a) :
    (couple j i w K).E p a ≅ (M j i w b).obj (K.X p) :=
  Local.initial (derived j i) (read j i w) p b a h K

def abutment (K : CochainComplex (Spec R).Modules ℤ) [K.IsStrictlyGE 0] (a : ℤ) :
    (couple j i w K).D 0 a ≅ (H j i w a).obj (Local.image K) :=
  Local.abutment (derived j i) (read j i w) K a

lemma bounded (K : CochainComplex (Spec R).Modules ℤ) (m : ℤ) [K.IsStrictlyGE 0]
    [K.IsStrictlyLE m] : (couple j i w K).Bounded m :=
  Local.bounded (derived j i) (read j i w) K m

end IsoComm.V23.Page.Supports
