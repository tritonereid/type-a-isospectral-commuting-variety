import Mathlib.Algebra.Homology.LinearYonedaObj
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# Functoriality and a quasi-isomorphism criterion for linear Hom complexes
-/

noncomputable section
namespace IsoComm.V19.Cech.Balance
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex CochainComplex.HomComplex
open scoped Classical
universe u v
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (R : Type) [CommRing R] [Linear R C]
variable {K L M N : CochainComplex C ℤ}


def pre (L : CochainComplex C ℤ) (f : M ⟶ K) :
    linearHomComplex R K L ⟶ linearHomComplex R M L where
  f n := ModuleCat.ofHom {
    toFun z := (Cochain.ofHom f).comp z (zero_add n)
    map_add' a b := Cochain.comp_add _ _ _ _
    map_smul' c a := Cochain.comp_smul _ _ _ _
  }
  comm' i j _ := by
    ext z : 2
    exact (δ_ofHom_comp f z j)

def post (K : CochainComplex C ℤ) (f : L ⟶ N) :
    linearHomComplex R K L ⟶ linearHomComplex R K N where
  f n := ModuleCat.ofHom {
    toFun z := z.comp (Cochain.ofHom f) (add_zero n)
    map_add' a b := Cochain.add_comp _ _ _ _
    map_smul' c a := Cochain.smul_comp _ _ _ _
  }
  comm' i j _ := by
    ext z : 2
    exact (δ_comp_ofHom z f j)

abbrev q (C : Type u) [Category.{v} C] [Abelian C] :=
  HomotopyCategory.quotient C (ComplexShape.up ℤ)

abbrev Homot (K L : CochainComplex C ℤ) (n : ℤ) :=
  (q C).obj K ⟶ (q C).obj (L⟦n⟧)

def induced (f : linearHomComplex R K L ⟶ linearHomComplex R M N) (n : ℤ) :=
  (default : ShortComplex.LeftHomologyMapData ((shortComplexFunctor _ _ n).map f)
    (linearLeftHomologyData R K L n) (linearLeftHomologyData R M N n))

lemma induced_apply (f : linearHomComplex R K L ⟶ linearHomComplex R M N) (n : ℤ)
    (x : Cocycle K L n) (y : Cocycle M N n) (h : f.f n x.val = y.val) :
    (induced R f n).φH (CohomologyClass.mk x) = CohomologyClass.mk y := by
  let u := induced R f n
  have he : u.φK x = y := by
    apply Subtype.ext
    exact (congrArg (fun z => z x) u.commi).trans h
  exact (congrArg (fun z => z x) u.commπ).trans (congrArg CohomologyClass.mk he)

lemma criterion (f : linearHomComplex R K L ⟶ linearHomComplex R M N)
    (a : ∀ n, Homot K L n → Homot M N n)
    (ha : ∀ n, Function.Bijective (a n)) (z : ∀ n, Cocycle K L n → Cocycle M N n)
    (hz : ∀ n x, f.f n x.val = (z n x).val)
    (hcomm : ∀ n x, a n ((q C).map (Cocycle.equivHomShift.symm x)) =
      (q C).map (Cocycle.equivHomShift.symm (z n x))) : QuasiIso f := by
  constructor
  intro n
  rw [quasiIsoAt_iff,(induced R f n).quasiIso_iff]
  have hb : Function.Bijective ((induced R f n).φH.hom) := by
    change Function.Bijective (show CohomologyClass K L n → CohomologyClass M N n
      from (induced R f n).φH.hom)
    rw [← Function.Bijective.of_comp_iff' (CohomologyClass.toHom_bijective M N n)]
    convert! (ha n).comp (CohomologyClass.toHom_bijective K L n) using 1
    funext u
    obtain ⟨x,rfl⟩ := u.mk_surjective
    change CohomologyClass.toHom ((induced R f n).φH (CohomologyClass.mk x)) = _
    erw [induced_apply R f n x (z n x) (hz n x)]
    exact (hcomm n x).symm
  exact (LinearEquiv.ofBijective (induced R f n).φH.hom hb).toModuleIso.isIso_hom

end IsoComm.V19.Cech.Balance

