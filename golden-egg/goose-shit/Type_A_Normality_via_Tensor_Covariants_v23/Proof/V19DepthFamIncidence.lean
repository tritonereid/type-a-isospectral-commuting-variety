import Proof.V19DepthFamEvaluation

/-! # The evaluation ideals and their sheaves in the determinant atlas -/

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

theorem incidence_chart (i : Fin n) (hS : S.Nonempty) :
    (incidence m i).atTest (.of (A S)) (Glued.baseMap S hS) =
      External.baseUniversal S i := by
  let a : ↥S := ⟨_,hS.choose_spec⟩
  let f := AlgHom.id ℂ (A S)
  have e : (chart a f).val = Glued.baseMap S hS := by
    change contramap (AlgHom.id ℂ (A S)) ≫ Glued.baseMap S hS = _
    rw [contra_id,Category.id_comp]
  rw [← e]
  change incidenceOn i _ _ = _
  rw [incidence_at,classify_chart]
  exact family_marked a i

theorem incidence_ordered (i : Fin n) (hS : S.Nonempty) :
    ((incidence m i).pull (Glued.pr₁ n m)).atTest (.of (U S)) (Glued.orderedMap S hS) =
      Hilb.universal S i := by
  change (incidence m i).atTest _ (Glued.orderedMap S hS ≫ Glued.pr₁ n m) = _
  rw [Glued.orderedMap_pr₁,Glued.forgetOrder,← TestIdeal.map,incidence_chart]
  exact External.pull_universal hS i

def Izi (m : ℕ) (i : Fin n) : (Glued.base n m).IdealSheafData := (incidence m i).sheaf

def Iuniv (m : ℕ) : (Glued.base 1 m).IdealSheafData := Izi m (0 : Fin 1)

lemma Izi_chart (i : Fin n) (hS : S.Nonempty) :
    ((Izi m i).comap (Glued.baseMap S hS)).ideal ⟨⊤,isAffineOpen_top _⟩ =
      (External.baseUniversal S i).map (Scheme.ΓSpecIso (.of (A S))).inv.hom := by
  rw [Izi,TestIdeal.on_spec,incidence_chart]

lemma Izi_ordered (i : Fin n) (hS : S.Nonempty) :
    (((Izi m i).comap (Glued.pr₁ n m)).comap (Glued.orderedMap S hS)).ideal
      ⟨⊤,isAffineOpen_top _⟩ =
      (Hilb.universal S i).map (Scheme.ΓSpecIso (.of (U S))).inv.hom := by
  rw [Izi,← TestIdeal.sheaf_pull,TestIdeal.on_spec,incidence_ordered]

end Global
end IsoComm.V19.Hilb.Frame

