import Proof.V19PrimeTest
import Proof.V19LocalH
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

/-! # Local cohomology detects the first nonvanishing Ext -/
noncomputable section
namespace IsoComm.V23.Support
open V19 V19.Hyper CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open DerivedCategory Pretriangulated localCohomology Opposite
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R]

set_option maxHeartbeats 400000

section
open ModuleCat.FilteredColimits

lemma preserves :
    PreservesFilteredColimitsOfSize.{0,0} (forget (ModuleCat.{1} R)) := by
  let : PreservesFilteredColimits (forget₂ (ModuleCat.{1} R) AddCommGrpCat.{1}) :=
    { preserves_filtered_colimits := fun _ _ _ =>
      { preservesColimit := fun {F} =>
        preservesColimit_of_preserves_colimit_cocone (colimitCoconeIsColimit F)
          (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit
            (F ⋙ forget₂ (ModuleCat.{1} R) AddCommGrpCat.{1})) } }
  let : PreservesFilteredColimits (forget (ModuleCat.{1} R)) :=
    Limits.comp_preservesFilteredColimits (forget₂ (ModuleCat.{1} R) AddCommGrpCat.{1})
      (forget AddCommGrpCat.{1})
  exact preservesSmallestFilteredColimits_of_preservesFilteredColimits (forget (ModuleCat.{1} R))

end

abbrev ringQuot (I : Ideal R) := ModuleCat.of R (R ⧸ I)

def thick (J : Ideal R) (i : (ℕᵒᵖ)ᵒᵖ) := (ringModIdeals (idealPowersDiagram J)).obj i.unop

lemma eventual_zero (J : Ideal R) (a : ℤ) (K : D R)
    (h : IsZero (localH J a K)) (i : (ℕᵒᵖ)ᵒᵖ)
    (x : Q.obj (single a (thick J i)) ⟶ K) :
    ∃ (j : (ℕᵒᵖ)ᵒᵖ) (f : i ⟶ j),
      (tests J a).map f.unop ≫ x = 0 := by
  let := preserves (R := R)
  let F := system J a K
  let y : F.obj i := x
  have : Subsingleton ↥(colimit F) := ModuleCat.isZero_iff_subsingleton.mp h
  have hy : colimit.ι F i y = colimit.ι F i 0 := Subsingleton.elim _ _
  obtain ⟨j,f,hf⟩ := ((colimit.isColimit F).eq_iff' y 0).mp hy
  refine ⟨j,f,?_⟩
  rw [map_zero] at hf
  exact hf

lemma single_ext_iff (N M : ModuleCat.{0} R) (d : ℕ) :
    Subsingleton (Q.obj (single (d : ℤ) N) ⟶ Q.obj (single 0 M)) ↔
    Subsingleton (Ext N M d) := by
  refine ⟨fun h => ?_,single_test _ _ d (zero_add _) N M⟩
  let F := shiftFunctor (D R) (d : ℤ)
  let e : F.obj (Q.obj (single (d : ℤ) N)) ≅ Q.obj (single 0 N) :=
    ((singleFunctors _).shiftIso (d : ℤ) 0 d (by simp)).app N
  have h' : Subsingleton (F.obj (Q.obj (single (d : ℤ) N)) ⟶ F.obj (Q.obj (single 0 M))) :=
    F.asEquivalence.fullyFaithfulFunctor.homEquiv.symm.subsingleton
  have : Subsingleton (Q.obj (single 0 N) ⟶ F.obj (Q.obj (single 0 M))) :=
    (Iso.homCongr e.symm (Iso.refl _)).subsingleton
  exact @Equiv.subsingleton _ _ (Ext.homEquiv (X:=N) (Y:=M) (n:=d)) this

/-- A quotient map gives an injection on degree a tests if its kernel
has no maps to the target in degree a - 1. -/
lemma cancel_cover {N L : ModuleCat.{0} R} (q : N ⟶ L) [Epi q]
    {a : ℤ} {K : D R} (h : Subsingleton (Q.obj (single (a-1) (kernel q)) ⟶ K))
    (x : Q.obj (single a L) ⟶ K)
    (hx : (singleFunctor _ a).map q ≫ x = 0) : x = 0 := by
  let S := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk
    (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel q))
  have he := hS.map_of_exact (HomologicalComplex.single _ (.up ℤ) a)
  obtain ⟨g,hg⟩ := Triangle.yoneda_exact₃ (triangleOfSES he)
    (triangleOfSES_distinguished he) x hx
  let e : (Q.obj (single a (kernel q)))⟦(1:ℤ)⟧ ≅ Q.obj (single (a-1) (kernel q)) :=
    ((singleFunctors _).shiftIso 1 (a-1) a (by omega)).app _
  have hs : Subsingleton ((Q.obj (single a (kernel q)))⟦(1:ℤ)⟧ ⟶ K) :=
    (Iso.homCongr e (Iso.refl _)).subsingleton
  exact hg.trans ((congrArg (fun w => (triangleOfSES he).mor₃ ≫ w)
    (hs.elim g 0)).trans (comp_zero))

end IsoComm.V23.Support
