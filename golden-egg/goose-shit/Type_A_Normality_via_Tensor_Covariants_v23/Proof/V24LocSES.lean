import Proof.V24ResDerived
import Proof.V24IntegralDerivedMap

/-! # A short exact sequence of complexes for cohomology with supports

The map to the direct image of the restriction is surjective on every
open when the source is injective. We use its actual kernel throughout.
-/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open V19.Cech.Direct DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 70000

variable {X : Scheme.{0}} (V : X.Opens)

lemma toOpen_epi (I : X.Modules) [Injective I] : Epi (toOpen V I) where
  left_cancellation := by
    intro C g h e
    apply hom_ext
    intro W
    ext a
    obtain ⟨b,rfl⟩ : ∃ b, (toOpen V I).app W b = a := by
      rw [toOpen, restrictAdjunction_unit_app_app]
      exact injective_flasque I _ _
    exact congrArg (fun v : I ⟶ C => v.app W b) e

def inclusion : supported V ⟶ 𝟭 X.Modules where
  app := incl V
  naturality _ _ f := supported_natural V f

abbrev extension := restrictFunctor V.ι ⋙ pushforward V.ι

def supportedSequence (K : CochainComplex.Plus X.Modules) :
    ShortComplex (CochainComplex X.Modules ℤ) :=
  ShortComplex.mk
    (X₂ := K.obj)
    ((inclusion V).mapCochainComplexPlus.app K).hom
    ((restrictAdjunction V.ι).unit.mapCochainComplexPlus.app K).hom (by
      ext i : 1
      exact kernel.condition (toOpen V (K.obj.X i)))

lemma supported_exact (K : CochainComplex.Plus X.Modules)
    (hK : ∀ i, Injective (K.obj.X i)) : (supportedSequence V K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  have := hK i
  exact { exact := ShortComplex.exact_kernel (toOpen V (K.obj.X i)),
          mono_f := incl_mono V (K.obj.X i), epi_g := toOpen_epi V (K.obj.X i) }

end IsoComm.V23.Support
