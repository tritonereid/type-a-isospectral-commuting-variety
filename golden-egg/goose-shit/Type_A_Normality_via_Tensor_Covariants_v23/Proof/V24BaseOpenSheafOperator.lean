import Proof.V24BaseOpenOperator

/-!
# Operator equivariance of the ambient sheaf map on degree zero

Transport along the affine and ordered Čech presentations gives
an equivariant map for the actual direct image in (5).
-/

noncomputable section
namespace IsoComm.V23.BaseOpen
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000
open AlgebraicGeometry Scheme.Modules
open V19 V19.Cx V19.Hilb V19.Hilb.Incidence
open V19.Hilb.Compare Coloring
variable {n m : ℕ}
open V19.Hyper V19.Hilb.External Sheaves

section

variable {D : Type*} [Category D]
variable {X Y A B : D} {f : X ⟶ X} {g : Y ⟶ Y} {p : A ⟶ A} {q : B ⟶ B}

lemma inverse_intertwines (v : Y ≅ B) (k : g ≫ v.hom = v.hom ≫ q) :
    q ≫ v.inv = v.inv ≫ g := by
  rw [← cancel_mono v.hom, Category.assoc, Category.assoc, k, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

lemma transfer_op (u : X ≅ A) (v : Y ≅ B) (s : A ≅ B)
    (h : f ≫ u.hom = u.hom ≫ p) (k : g ≫ v.hom = v.hom ≫ q)
    (l : p ≫ s.hom = s.hom ≫ q) :
    f ≫ (u ≪≫ s ≪≫ v.symm).hom = (u ≪≫ s ≪≫ v.symm).hom ≫ g := by
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, h, Category.assoc,
    ← Category.assoc p, l, Category.assoc, Category.assoc, Category.assoc,
    inverse_intertwines v k]

lemma transfer_read {W : D} (u : X ≅ A) (v : Y ≅ B) (s : A ≅ B) (b : B ⟶ W) :
    (u ≪≫ s ≪≫ v.symm).hom ≫ v.hom ≫ b = u.hom ≫ s.hom ≫ b := by
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc]

end

def geoAct : Compare.Action n m → (push5 n m ⟶ push5 n m)
  | .inl p => geometricQ p
  | .inr σ => geometricS n σ

lemma identify_natural (a : Compare.Action n m) :
    operator (tensorEnd a) ≫ (identify5 n m).hom = (identify5 n m).hom ≫ geoAct a := by
  cases a with
  | inl p => exact IsoComm.V23.Affine.pushComparison_natural (presentation5 n m) (respectsQ p)
  | inr σ => exact IsoComm.V23.Affine.pushComparison_natural (presentation5 n m) (respectsS n σ)

lemma operator_read {K : Hyper.Complex (R n m)} (u : K ⟶ K) :
    (homologyFunctor _ 0).map (operator u) ≫
      (IsoComm.V23.Affine.transport (R:=Sheaves.ring n m) 0 K).hom =
    (IsoComm.V23.Affine.transport (R:=Sheaves.ring n m) 0 K).hom ≫
      (tilde.functor (Sheaves.ring n m)).map (Hmap u 0) := by
  rw [Sheaves.operator, ← IsoComm.V23.Affine.send_map]
  exact IsoComm.V23.Affine.transport_natural (R:=Sheaves.ring n m) 0 (imageMap u)

abbrev readModel (n m : ℕ) :
    (homologyFunctor _ 0).obj (push5 n m) ≅
      (tilde.functor (Sheaves.ring n m)).obj (H (model5 n m).complex 0) :=
  (homologyFunctor _ 0).mapIso (identify5 n m).symm ≪≫
    IsoComm.V23.Affine.transport (R:=Sheaves.ring n m) 0 (model5 n m).complex

lemma operator_model (a : Compare.Action n m) :
    (homologyFunctor _ 0).map (geoAct a) ≫ (readModel n m).hom =
      (readModel n m).hom ≫ (tilde.functor (Sheaves.ring n m)).map (Hmap (tensorEnd a) 0) := by
  have hi := inverse_intertwines (identify5 n m) (identify_natural a)
  rw [readModel,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,← Category.assoc,
    ← Functor.map_comp,hi,Functor.map_comp,Category.assoc,operator_read,Category.assoc]

def ambientBase (n m : ℕ) :
    (homologyFunctor _ 0).obj (covariants n m) ≅ (homologyFunctor _ 0).obj (push5 n m) :=
  IsoComm.V23.Affine.transport (R:=Sheaves.ring n m) 0 (C n m) ≪≫
    (tilde.functor (Sheaves.ring n m)).mapIso (basic n m) ≪≫ (readModel n m).symm

theorem ambient_equivariant (a : Compare.Action n m) :
    (homologyFunctor _ 0).map (operator (ca a)) ≫ (ambientBase n m).hom =
      (ambientBase n m).hom ≫ (homologyFunctor _ 0).map (geoAct a) := by
  apply transfer_op _ _ _ (operator_read (ca a)) (operator_model a)
  rw [Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp, basic_equivariant]

theorem ambientBase_coordinates (n m : ℕ) :
    (ambientBase n m).hom ≫ (readPush n m).hom = (readCov n m).hom := by
  have he : (readPush n m).hom = (readModel n m).hom ≫
      (tilde.functor (Sheaves.ring n m)).map (tensorRead n m).hom := by
    simp only [readPush,readModel,Iso.trans_hom,Category.assoc,Functor.mapIso_hom]
  rw [he,ambientBase,transfer_read,Functor.mapIso_hom,← Functor.map_comp,basic_coordinates]
  rfl


end IsoComm.V23.BaseOpen
