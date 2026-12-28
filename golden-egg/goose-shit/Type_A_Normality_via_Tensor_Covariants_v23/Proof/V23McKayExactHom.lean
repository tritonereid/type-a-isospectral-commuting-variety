import Proof.V23McKayChain
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# Testing derived Hom by cycles in a cochain complex

Given either a K-projective source or a K-injective target, vanishing
of derived morphisms from a single object is equivalent to exactness
of the corresponding complex of ordinary morphisms.
-/

noncomputable section
namespace IsoComm.V23.McKay.Chain
open CategoryTheory CategoryTheory.Limits DerivedCategory HomologicalComplex
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 540000

variable {C : Type 1} [Category.{0} C] [Abelian C] (X : C) (K : CochainComplex C ℤ)
  (n : ℤ)

def ExactHom : Prop :=
  ∀ f : X ⟶ K.X n, f ≫ K.d n (n+1) = 0 →
    ∃ g : X ⟶ K.X (n-1), g ≫ K.d (n-1) n = f

abbrev stalk : CochainComplex C ℤ := (HomologicalComplex.single C (.up ℤ) n).obj X

lemma from_single_exact (f : stalk X n ⟶ K) (h : ExactHom X K n) : Nonempty (Homotopy f 0) := by
  let e := singleObjXSelf (.up ℤ) n X
  obtain ⟨g,hg⟩ := h (e.inv ≫ f.f n) (by rw [Category.assoc,f.comm]; simp [stalk])
  let k (i j : ℤ) : (stalk X n).X i ⟶ K.X j :=
    if hi : i = n then
      if hj : j = n-1 then by subst i; subst j; exact e.hom ≫ g
      else 0
    else 0
  refine ⟨⟨k,?_,?_⟩⟩
  · intro i j hij
    by_cases hi : i = n
    · subst i
      have h' : j ≠ n-1 := by change ¬j+1 = n at hij; omega
      simp [k,h']
    · simp [k,hi]
  · intro i
    by_cases hi : i = n
    · subst i
      rw [prevD_eq k (j':=n-1) (by change n-1+1 = n; omega)]
      change f.f n = (stalk X n).d n _ ≫ _ + _ + _
      simp only [stalk,single_obj_d,zero_comp,zero_add,zero_f,add_zero]
      simp [k,hg]
    · exact (isZero_single_obj_X (.up ℤ) n X i hi).eq_of_src _ _

lemma single_exact_iff (h : Computes (stalk X n) K) :
    Subsingleton ((singleFunctor C n).obj X ⟶ Q.obj K) ↔ ExactHom X K n := by
  constructor
  · intro hs f hf
    let c : stalk X n ⟶ K := mkHomFromSingle f (by
      intro j hj
      change n+1 = j at hj
      subst j
      exact hf)
    obtain ⟨k⟩ := (map_eq_iff h c 0).mp (hs.elim _ _)
    let e := singleObjXSelf (.up ℤ) n X
    refine ⟨e.inv ≫ k.hom n (n-1),?_⟩
    have he := k.comm n
    rw [prevD_eq k.hom (j':=n-1) (by change n-1+1 = n; omega)] at he
    change c.f n = (stalk X n).d n _ ≫ _ + _ + _ at he
    simp only [c,stalk,mkHomFromSingle_f,single_obj_d,zero_comp,zero_add,zero_f,add_zero] at he
    rw [Category.assoc,← he]
    exact e.inv_hom_id_assoc _
  · intro h'
    refine subsingleton_of_forall_eq 0 fun f => ?_
    obtain ⟨f,rfl⟩ := represents_map h f
    exact ((map_eq_iff h f 0).mpr (from_single_exact X K n f h')).trans (Q.map_zero _ _)

def shiftOut (X : C) (Y : DerivedCategory C) (n : ℤ) :
    ((singleFunctor C n).obj X ⟶ Y) ≃ ((singleFunctor C 0).obj X ⟶ Y⟦n⟧) :=
  (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ n)).homEquiv.trans
    ((((singleFunctors C).shiftIso n 0 n (by simp)).app X).homCongr (Iso.refl _))

variable {M : C} (I : InjectiveResolution M)

lemma resolution_exact {i : ℕ}
    (h : ∀ f : X ⟶ I.cocomplex.X (i+1), f ≫ I.cocomplex.d (i+1) (i+2) = 0 →
      ∃ g : X ⟶ I.cocomplex.X i, g ≫ I.cocomplex.d i (i+1) = f) :
    ExactHom X I.cochainComplex (↑(i+1) : ℤ) := by
  intro f hf
  let n : ℤ := ↑(i+1)
  let e := I.cochainComplexXIso n (i+1) rfl
  let a := I.cochainComplexXIso (n-1) i (by omega)
  let b := I.cochainComplexXIso (n+1) (i+2) (by omega)
  have he : (f ≫ e.hom) ≫ I.cocomplex.d (i+1) (i+2) = 0 := by
    rw [← cancel_mono b.inv,Category.assoc,Category.assoc,zero_comp]
    exact (congrArg (f ≫ ·) (I.cochainComplex_d n (n+1) (i+1) (i+2) rfl (by omega)).symm).trans hf
  obtain ⟨g,hg⟩ := h _ he
  refine ⟨g ≫ a.inv,?_⟩
  rw [I.cochainComplex_d (n-1) n i (i+1) (by omega) rfl]
  change (g ≫ a.inv) ≫ a.hom ≫ _ ≫ e.inv = f
  rw [Category.assoc,Iso.inv_hom_id_assoc,← Category.assoc,hg,Category.assoc,
    Iso.hom_inv_id,Category.comp_id]

variable [HasExt.{0} C]

lemma ext_vanish (i : ℕ)
    (h : ∀ f : X ⟶ I.cocomplex.X (i+1), f ≫ I.cocomplex.d (i+1) (i+2) = 0 →
      ∃ g : X ⟶ I.cocomplex.X i, g ≫ I.cocomplex.d i (i+1) = f) :
    Subsingleton (Abelian.Ext.{0} X M (i+1)) := by
  have : I.cochainComplex.IsKInjective :=
    CochainComplex.isKInjective_of_injective _ 0
  let n : ℤ := ↑(i+1)
  have h' := (single_exact_iff X I.cochainComplex n
    (CochainComplex.IsKInjective.Qh_map_bijective _ _)).mpr (resolution_exact X I h)
  let e : (singleFunctor C 0).obj M ≅ Q.obj I.cochainComplex := asIso (Q.map I.ι')
  let b := (shiftOut X (Q.obj I.cochainComplex) n).symm
  let d := (Iso.refl ((singleFunctor C 0).obj X)).homCongr ((shiftFunctor _ n).mapIso e)
  exact (b.injective.comp (d.injective.comp (Abelian.Ext.homEquiv (X:=X) (Y:=M) (n:=i+1)).injective)).subsingleton

end IsoComm.V23.McKay.Chain
