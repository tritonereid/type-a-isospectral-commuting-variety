import Proof.V24PageExact

/-! # The exact couple from a finite complex of sheaves -/

noncomputable section
namespace IsoComm.V23.Page.Local
open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false

universe v u
variable {A : Type u} [Category.{v} A] [Abelian A]
variable {B : Type u} [Category.{v} B] [Abelian B]
variable {R : Type} [CommRing R] (F : DerivedCategory.Plus A ⥤ DerivedCategory B)
  [F.CommShift ℤ] [F.IsTriangulated] (G : B ⥤ ModuleCat.{0} R) [G.Additive] [G.PreservesHomology]

open Cut

variable (K : CochainComplex A ℤ)

def i (p q a : ℤ) : (H F G a).obj (D K q) →ₗ[R] (H F G a).obj (D K p) :=
  if h : p ≤ q then ((H F G a).map (I K h)).hom else 0

omit [G.PreservesHomology] [G.Additive] [F.IsTriangulated] [F.CommShift ℤ] in
lemma i_eq {p q : ℤ} (hpq : p ≤ q) (a : ℤ) :
    i F G K p q a = ((H F G a).map (I K hpq)).hom :=
  dite_eq_left hpq

/-- The exact couple attached to the ordinary filtration by terms. -/
def couple : Couple R where
  D p a := (H F G a).obj (D K p)
  E p a := (H F G a).obj (E K p)
  i := i F G K
  j p a := ((H F G a).map (J K p)).hom
  k p a b := δ F G (triangle K p) a b
  i_id p a x := by
    rw [i_eq F G K le_rfl,I_id,CategoryTheory.Functor.map_id]
    rfl
  i_comp p q t a hpq hqt x := by
    rw [i_eq F G K hpq,i_eq F G K hqt,i_eq F G K (hpq.trans hqt),← I_comp K hpq hqt,
      Functor.map_comp]
    rfl
  ij p a := by
    rw [i_eq F G K (show p ≤ p+1 by omega)]
    exact exact₂ F G (triangle K p) (distinguished K p) a
  jk p a b h := exact₃ F G (triangle K p) (distinguished K p) a b h
  ki p a b h := by
    rw [i_eq F G K (show p ≤ p+1 by omega)]
    exact exact₁ F G (triangle K p) (distinguished K p) a b h

lemma bounded (m : ℤ) [K.IsStrictlyGE 0] [K.IsStrictlyLE m] :
    (couple F G K).Bounded m where
  lower p q a hpq hq := by
    change Function.Bijective (i F G K p q a)
    rw [i_eq F G K hpq]
    have := I_iso K hpq hq
    exact ⟨(ModuleCat.mono_iff_injective _).mp inferInstance,
      (ModuleCat.epi_iff_surjective _).mp inferInstance⟩
  upper p a hm := ModuleCat.isZero_iff_subsingleton.mp ((H F G a).map_isZero (D_zero K hm))

variable {K} {L : CochainComplex A ℤ} (f : K ⟶ L)

/-- A morphism of complexes preserves the filtration and its connecting maps. -/
def coupleMap : (couple F G K).Hom (couple F G L) where
  D p a := ((H F G a).map (mapD f p)).hom
  E p a := ((H F G a).map (mapE f p)).hom
  i p q a h x := by
    change ((H F G a).map (mapD f p)).hom (i F G K p q a x) = i F G L p q a _
    rw [i_eq F G K h,i_eq F G L h]
    have e := congrArg (H F G a).map (I_nat f h)
    rw [Functor.map_comp,Functor.map_comp] at e
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e.symm) x
  j p a x := by
    have e := congrArg (H F G a).map (J_nat f p)
    rw [Functor.map_comp,Functor.map_comp] at e
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e.symm) x
  k p a b h x := δ_nat F G (triangle K p) a b (triangleMap f p) h x

end IsoComm.V23.Page.Local
