import Proof.V19DepthFamIncidence

/-! # The individual universal ideals are pulled back from the one-point incidence scheme -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Global
open MvPolynomial
variable {n m : ℕ} {S W : Finset (Fin (count n m))}

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {T B D : Type} [CommRing T] [CommRing B] [CommRing D]
  [Algebra ℂ T] [Algebra ℂ B] [Algebra ℂ D]

set_option backward.isDefEq.respectTransparency.types false

def pick (i : Fin n) : Coord 1 →ₐ[ℂ] Coord n :=
  rename (Sum.map (fun _ => i) (fun _ => i))

def selectPoint (m : ℕ) (i : Fin n) : Glued.base n m ⟶ Glued.base 1 m :=
  (marked_product 1 m).lift (forget n m) (mark n m ≫ contramap (pick i))
    (by rw [Category.assoc,contra_scal,mark_scal,forget_scal])

@[reassoc] lemma select_forget (m : ℕ) (i : Fin n) :
    selectPoint m i ≫ forget 1 m = forget n m :=
  (marked_product 1 m).lift_fst _ _ _

@[reassoc] lemma select_mark (m : ℕ) (i : Fin n) :
    selectPoint m i ≫ mark 1 m = mark n m ≫ contramap (pick i) :=
  (marked_product 1 m).lift_snd _ _ _

def selected (i : Fin n) (F : Points n m T) : Points 1 m T :=
  ⟨F.val ≫ selectPoint m i,by
    rw [Category.assoc,← forget_scal 1 m,select_forget_assoc,forget_scal,F.property]⟩

lemma selected_ideal (i : Fin n) (F : Points n m T) :
    (classify 1 m T (selected i F)).val.I = (classify n m T F).val.I := by
  have e : forgetPoint (selected i F) = forgetPoint F := by
    apply Subtype.ext
    change (F.val ≫ selectPoint m i) ≫ forget 1 m = _
    rw [Category.assoc,select_forget]
    rfl
  rw [← forget_ideal,e,forget_ideal]

lemma selected_coordinates (i : Fin n) (F : Points n m T) :
    coordinates (classify 1 m T (selected i F)).val =
      (coordinates (classify n m T F).val).comp (pick i) := by
  apply contra_inj
  rw [contra_comp,← mark_coordinates,← mark_coordinates]
  change (F.val ≫ selectPoint m i) ≫ mark 1 m = _
  rw [Category.assoc,select_mark,Category.assoc]

lemma selected_incident (i : Fin n) (F : Points n m T) :
    (classify 1 m T (selected i F)).val.incident 0 =
      (classify n m T F).val.incident i := by
  have hx := DFunLike.congr_fun (selected_coordinates i F) (X (.inl 0))
  have hy := DFunLike.congr_fun (selected_coordinates i F) (X (.inr 0))
  rw [AlgHom.comp_apply,pick,rename_X,coordinates,coordinates,aeval_X,aeval_X] at hx hy
  change (classify 1 m T (selected i F)).val.x 0 = (classify n m T F).val.x i at hx
  change (classify 1 m T (selected i F)).val.y 0 = (classify n m T F).val.y i at hy
  rw [Family.incident,Family.incident,selected_ideal,Family.atMark,Family.atMark,hx,hy]

lemma selected_test (m : ℕ) (i : Fin n) {R : CommRingCat.{0}}
    (f : Spec R ⟶ Glued.base n m) :
    ((incidence m (0 : Fin 1)).pull (selectPoint m i)).atTest R f =
      (incidence m i).atTest R f := by
  let := scalarOf f
  let F := testPoint f
  change incidenceOn 0 (.of R) (selected i F).val = incidenceOn i (.of R) F.val
  rw [incidence_at,incidence_at,selected_incident]

/-- The marked incidence ideal as an actual pullback of the universal
closed subscheme ideal. -/
theorem universal_pull (m : ℕ) (i : Fin n) :
    (Iuniv m).comap (selectPoint m i) = Izi m i := by
  rw [Iuniv,Izi,Izi,← TestIdeal.sheaf_pull]
  apply Scheme.IdealSheafData.ext
  funext V
  exact selected_test m i V.property.fromSpec

end Global
end IsoComm.V19.Hilb.Frame

