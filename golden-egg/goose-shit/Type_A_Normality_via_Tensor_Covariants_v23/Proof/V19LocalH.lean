import Proof.V19Hyper
import Mathlib.Algebra.Homology.LocalCohomology
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Algebra.Category.ModuleCat.Localization
import Mathlib.RingTheory.Depth.Basic

/-!
# Local cohomology of complexes on an affine base

The direct system uses the same quotient ring diagram as mathlib's
module-valued local cohomology. Its values are derived Hom groups in
the ambient derived category. The module universe is enlarged to
retain the actual morphisms in that category.
-/

noncomputable section
namespace IsoComm.V19.Hyper
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open DerivedCategory localCohomology
attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R]

abbrev D (R : Type) [CommRing R] := DerivedCategory (ModuleCat.{0} R)

def tests (J : Ideal R) (a : ℤ) : ℕᵒᵖ ⥤ D R :=
  ringModIdeals (idealPowersDiagram J) ⋙ singleFunctor _ a

def system (J : Ideal R) (a : ℤ) (K : D R) :
    (ℕᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} R :=
  (tests J a).op ⋙ (linearYoneda R (D R)).obj K

/-- Local cohomology in degree a, as a direct limit of hyper-Ext. -/
def localH (J : Ideal R) (a : ℤ) (K : D R) : ModuleCat.{1} R :=
  colimit (system J a K)

def LowerBound (J : Ideal R) (r : ℕ) (K : D R) : Prop :=
  ∀ (N : ModuleCat.{0} R), J ≤ (Module.annihilator R N).radical →
  ∀ (a : ℤ), a < r → Subsingleton (Q.obj (single a N) ⟶ K)

theorem LowerBound.vanish {J : Ideal R} {r : ℕ} {K : D R} (h : LowerBound J r K)
    (a : ℤ) (ha : a < r) : IsZero (localH J a K) := by
  rw [IsZero.iff_id_eq_zero,localH]
  apply colimit.hom_ext
  intro t
  have hv : IsZero ((system J a K).obj t) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    apply h (ModuleCat.of R (R ⧸ (J ^ t.unop.unop))) _ a ha
    simp only [ModuleCat.coe_of,Ideal.annihilator_quotient]
    exact fun x hx => ⟨t.unop.unop, Ideal.pow_mem_pow hx _⟩
  exact hv.eq_of_src _ _

abbrev Complex (R : Type) [CommRing R] := CochainComplex (ModuleCat.{0} R) ℕ

/-- The image in the derived category, with zero terms in negative degrees. -/
def image (K : Complex R) : D R :=
  Q.obj (K.extend ComplexShape.embeddingUpNat)

def localize (S : Submonoid R) : ModuleCat.{0} R ⥤ ModuleCat.{0} (Localization S) where
  obj M := ModuleCat.of _ (LocalizedModule S M)
  map f := ModuleCat.ofHom (LocalizedModule.map S f.hom)
  map_id M := by
    apply ModuleCat.hom_ext
    exact LocalizedModule.map_id S
  map_comp {M N U} f g := by
    apply ModuleCat.hom_ext
    change LocalizedModule.map S (g.hom.comp f.hom) =
      (LocalizedModule.map S g.hom).comp (LocalizedModule.map S f.hom)
    ext x
    induction x using LocalizedModule.induction_on with
    | _ x t => simp

instance (S : Submonoid R) : (localize S).Additive where
  map_add := by
    intro M N f g
    exact congrArg ModuleCat.ofHom (map_add (LocalizedModule.map S) f.hom g.hom)

def stalk (P : Ideal R) [P.IsPrime] (K : Complex R) : Complex (Localization.AtPrime P) :=
  ((localize P.primeCompl).mapHomologicalComplex _).obj K

abbrev loc (P : Ideal R) [P.IsPrime] (M : Type) [AddCommGroup M] [Module R M] :=
  ModuleCat.of (Localization.AtPrime P) (LocalizedModule.AtPrime P M)

lemma lower_of_depth (J : Ideal R) (r : ℕ) (K : Complex R)
    (h : ∀ (N : ModuleCat.{0} R), J ≤ (Module.annihilator R N).radical →
      ∀ j : ℕ, j < r → (↑(r-j) : ℕ∞) ≤ N.depth (K.X j)) :
    LowerBound J r (image K) := by
  intro N hN a ha
  apply derived.{0,1,0} (K.extend ComplexShape.embeddingUpNat) 0 N a
  intro i d hi hd
  have hi' : ComplexShape.embeddingUpNat.f i.toNat = i := Int.toNat_of_nonneg hi
  let e := K.extendXIso ComplexShape.embeddingUpNat hi'
  apply ModuleCat.subsingleton_ext_of_lt_depth
  have he : N.depth ((K.extend ComplexShape.embeddingUpNat).X i) =
      N.depth (K.X i.toNat) :=
    ModuleCat.depth_eq_of_linearEquiv (LinearEquiv.refl R N) e.toLinearEquiv
  rw [he]
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (show d < r-i.toNat by omega))
    (h N hN i.toNat (by omega))

end IsoComm.V19.Hyper

