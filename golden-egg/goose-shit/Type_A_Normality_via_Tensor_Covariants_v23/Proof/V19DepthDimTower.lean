import Proof.V19DepthDimAffine

/-! # Bounding a component by the base and the generic fiber -/

noncomputable section
namespace IsoComm.V19.Hilb.Dimension
open Algebra
open scoped TensorProduct

lemma tower (k A B K L T : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]
    [Field L] [Algebra k L] [Algebra B L] [IsScalarTower k B L] [IsFractionRing B L]
    [Algebra K L] [IsScalarTower k K L]
    [CommRing T] [Algebra K T] [Algebra.FiniteType K T] (f : T →ₐ[K] L)
    (h : ∀ b : B, ∃ t : T, f t = algebraMap B L b) :
    ringKrullDim B ≤ ringKrullDim A + ringKrullDim T := by
  have : Algebra.FiniteType K f.range :=
    Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have : IsFractionRing f.range L := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨a,b,_,e⟩ := IsFractionRing.div_surjective B z
    exact ⟨⟨_,h a⟩,⟨_,h b⟩,e.symm⟩
  obtain ⟨a,ha,ha'⟩ := affine_fraction k A K
  obtain ⟨b,hb,hb'⟩ := affine_fraction k B L
  obtain ⟨c,hc,hc'⟩ := affine_fraction K f.range L

  have e := trdeg_add_eq k K (A:=L)
  rw [ha',hb',hc',← Nat.cast_add] at e
  have he : a + c = b := Nat.cast_injective e
  rw [ha,hb,← he,Nat.cast_add,← hc]
  exact add_le_add_right (ringKrullDim_le_of_surjective f.rangeRestrict.toRingHom
    f.rangeRestrict_surjective) _

variable (k : Type) [Field k] {A B : Type} [CommRing A] [CommRing B] [Algebra k A]
  [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.FiniteType k A]
  [Algebra.FiniteType k B] [Algebra.FiniteType A B]

include k in
theorem tower_cut (P : Ideal A) [P.IsPrime] (Q : Ideal B) [Q.IsPrime]
    (h : P = Q.under A) (u : B) (hu : u ∈ Q) :
    ringKrullDim (B ⧸ Q) ≤ ringKrullDim (A ⧸ P) +
      ringKrullDim (P.Fiber B ⧸ Ideal.span {(1 : P.ResidueField) ⊗ₜ[A] u}) := by
  let g := Ideal.ResidueField.mapₐ P Q (IsScalarTower.toAlgHom k A B) h
  let : Algebra P.ResidueField Q.ResidueField := g.toRingHom.toAlgebra
  have : IsScalarTower k P.ResidueField Q.ResidueField :=
    .of_algebraMap_eq fun c => (g.commutes c).symm
  have : IsScalarTower A P.ResidueField Q.ResidueField := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rw [IsScalarTower.algebraMap_apply A B Q.ResidueField]
    exact (Ideal.ResidueField.map_algebraMap P Q (algebraMap A B) h a).symm

  let f : P.Fiber B →ₐ[P.ResidueField] Q.ResidueField :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) (IsScalarTower.toAlgHom A B _)
      fun _ _ => .all _ _
  have hf (x : B) : f (1 ⊗ₜ[A] x) = algebraMap B Q.ResidueField x := by
    unfold f
    rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
    rfl
  let J := Ideal.span {(1 : P.ResidueField) ⊗ₜ[A] u}
  have hJ : J ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro z rfl
    exact (hf u).trans (Ideal.algebraMap_residueField_eq_zero.mpr hu)
  let F := Ideal.Quotient.liftₐ J f (fun _ hx => hJ hx)
  apply tower k (A ⧸ P) (B ⧸ Q) P.ResidueField Q.ResidueField _ F
  intro b
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨Ideal.Quotient.mk J (1 ⊗ₜ[A] x),hf x⟩

end IsoComm.V19.Hilb.Dimension
