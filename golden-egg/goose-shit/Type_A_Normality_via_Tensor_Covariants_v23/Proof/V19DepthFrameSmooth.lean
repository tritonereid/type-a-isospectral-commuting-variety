import Proof.V19DepthFrame
import Proof.V19DepthSmooth

/-! # A criterion for smooth quotients to carry the entire source scheme -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

open Module LinearMap KaehlerDifferential Algebra Algebra.Extension TensorProduct

universe v
variable {k : Type*} {A : Type v} [Field k] [CommRing A] [Algebra k A]

/- The square-zero extension of a smooth quotient splits even if the ambient
algebra is singular. -/
set_option backward.isDefEq.respectTransparency.types false in
lemma split_cotangent [Algebra.FormallySmooth k A] (P : Algebra.Extension k A) :
    ∃ l, l ∘ₗ P.cotangentComplex = LinearMap.id := by
  let f := IsScalarTower.toAlgHom k P.Ring A
  have hs : Function.Surjective f.kerSquareLift :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ P.algebraMap_surjective
  have hn : IsNilpotent (RingHom.ker f.kerSquareLift.toRingHom) := by
    refine ⟨2,?_⟩
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
    rfl
  obtain ⟨l,hl⟩ :=
    (retractionKerCotangentToTensorEquivSection (R := k) P.algebraMap_surjective).symm
      ⟨_,FormallySmooth.comp_liftOfSurjective (AlgHom.id k A) f.kerSquareLift hs hn⟩
  let e : P.ker.Cotangent ≃ₗ[P.Ring] P.Cotangent :=
    { __ := AddEquiv.refl _, map_smul' r m := by ext1; simp; rfl }
  exact ⟨(e.comp l).extendScalarsOfSurjective P.algebraMap_surjective,
    LinearMap.ext (DFunLike.congr_fun hl : _)⟩


lemma vanishing_criterion {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (h : ∀ p : Ideal A, ∀ [p.IsPrime], ∀ g : M →ₗ[A] p.ResidueField, g = 0) :
    Subsingleton M := by
  apply (Module.support_eq_empty_iff (R := A)).mp
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  have := (Module.mem_support_iff_nontrivial_residueField_tensorProduct p).mp hp
  let L := p.asIdeal.ResidueField
  obtain ⟨x,hx⟩ := exists_ne (0 : L ⊗[A] M)
  apply hx
  apply (Module.forall_dual_apply_eq_zero_iff L _).mp
  intro g
  obtain ⟨f,rfl⟩ := (LinearMap.liftBaseChangeEquiv L).surjective g
  rw [h p.asIdeal f,map_zero]
  rfl


variable {B L : Type*} [CommRing B] [Algebra k B] [Algebra B A] [IsScalarTower k B A]
    [Field L] [Algebra k L] [Algebra B L] [Algebra A L]
    [IsScalarTower B A L] [IsScalarTower k A L] [IsScalarTower k B L]

omit [IsScalarTower k A L] [IsScalarTower k B L] in
lemma tangent_surj (hs : Function.Surjective (algebraMap B A)) (d : ℕ)
    (hA : Module.Finite L (Derivation k A L) ∧ d ≤ finrank L (Derivation k A L))
    (hB : Module.Finite L (Derivation k B L) ∧ finrank L (Derivation k B L) ≤ d) :
    Function.Surjective (Derivation.compAlgebraMap (R := k) B (B := A) (M := L)) := by
  let t : Derivation k A L →ₗ[L] Derivation k B L :=
    { toFun := Derivation.compAlgebraMap B
      map_add' := fun _ _ => Derivation.ext fun _ => rfl
      map_smul' := fun _ _ => Derivation.ext fun _ => rfl }
  have hi : Function.Injective t := by
    intro x y h
    ext a
    obtain ⟨b,rfl⟩ := hs a
    exact DFunLike.congr_fun h b
  have := hA.1
  have := hB.1
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
      (hB.2.trans hA.2))).mp hi

omit [IsScalarTower k A L] in
lemma cotangent_dual_zero [Algebra.FormallySmooth k A] (P : Algebra.Extension k A)
    [Algebra P.Ring L] [IsScalarTower P.Ring A L] [IsScalarTower k P.Ring L]
    (d : ℕ)
    (hA : Module.Finite L (Derivation k A L) ∧ d ≤ finrank L (Derivation k A L))
    (hB : Module.Finite L (Derivation k P.Ring L) ∧ finrank L (Derivation k P.Ring L) ≤ d)
    (g : P.Cotangent →ₗ[A] L) : g = 0 := by
  obtain ⟨l,hl⟩ := split_cotangent P
  let v : Ω[P.Ring⁄k] →ₗ[P.Ring] L :=
    ((g.comp l).restrictScalars P.Ring).comp (TensorProduct.mk P.Ring A _ 1)
  obtain ⟨E,hE⟩ := tangent_surj P.algebraMap_surjective d hA hB
    (v.compDer (KaehlerDifferential.D k P.Ring))
  ext x
  obtain ⟨x,rfl⟩ := Extension.Cotangent.mk_surjective x
  change g (Extension.Cotangent.mk x) = 0
  have e : l (P.cotangentComplex (Extension.Cotangent.mk x)) =
      Extension.Cotangent.mk x := LinearMap.congr_fun hl _
  rw [← e,P.cotangentComplex_mk]
  change (v.compDer (KaehlerDifferential.D k P.Ring)) x.val = 0
  rw [← hE,Derivation.compAlgebraMap_apply,
    show algebraMap P.Ring A x.val = 0 from x.property,map_zero]


theorem idempotent [Algebra.FormallySmooth k A] (P : Algebra.Extension k A)
    [IsNoetherianRing P.Ring] (d : ℕ)
    (hA : ∀ p : Ideal A, ∀ [p.IsPrime],
      Module.Finite p.ResidueField (Derivation k A p.ResidueField) ∧
      d ≤ finrank p.ResidueField (Derivation k A p.ResidueField))
    (hB : ∀ (F : Type v) [Field F] [Algebra k F] [Algebra P.Ring F] [IsScalarTower k P.Ring F],
      Module.Finite F (Derivation k P.Ring F) ∧ finrank F (Derivation k P.Ring F) ≤ d) :
    IsIdempotentElem P.ker := by
  have : Module.Finite P.Ring P.Cotangent :=
    Module.Finite.of_surjective _ Extension.Cotangent.mk_surjective
  have : Module.Finite A P.Cotangent := .of_restrictScalars_finite P.Ring _ _
  apply P.ker.cotangent_subsingleton_iff.mp
  change Subsingleton P.Cotangent
  apply vanishing_criterion (A := A)
  intro p hp g
  let F := p.ResidueField
  let : Algebra P.Ring F := ((algebraMap A F).comp (algebraMap P.Ring A)).toAlgebra
  have : IsScalarTower P.Ring A F := .of_algebraMap_eq' rfl
  have : IsScalarTower k P.Ring F := .of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply P.Ring A F,
      ← IsScalarTower.algebraMap_apply k P.Ring A,
      ← IsScalarTower.algebraMap_apply k A F]
  exact cotangent_dual_zero P d (hA p) (hB F) g


omit [Algebra B A] [IsScalarTower k B A] in
/-- A surjection onto a smooth affine chart is an isomorphism if the tangent
bound is sharp and the image contains every closed point. -/
theorem force_injective [IsAlgClosed k] [Algebra.FormallySmooth k A]
    [Algebra.FiniteType k B] (f : B →ₐ[k] A) (hs : Function.Surjective f) (d : ℕ)
    (hA : ∀ p : Ideal A, ∀ [p.IsPrime],
      Module.Finite p.ResidueField (Derivation k A p.ResidueField) ∧
      d ≤ finrank p.ResidueField (Derivation k A p.ResidueField))
    (hB : ∀ (F : Type v) [Field F] [Algebra k F] [Algebra B F] [IsScalarTower k B F],
      Module.Finite F (Derivation k B F) ∧ finrank F (Derivation k B F) ≤ d)
    (he : ∀ b : B →ₐ[k] k, ∀ x : B, f x = 0 → b x = 0) :
    Function.Injective f := by
  let : Algebra B A := f.toAlgebra
  have : IsScalarTower k B A := .of_algebraMap_eq fun c => (f.commutes c).symm
  let P : Algebra.Extension k A := ⟨B,_,Function.surjInv_eq hs⟩
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have : IsNoetherianRing P.Ring := inferInstanceAs (IsNoetherianRing B)
  let I := RingHom.ker f.toRingHom
  have hi : I * I = I := idempotent P d hA hB
  have hz : I = ⊥ := by
    apply Smooth.nak
    intro p hp
    obtain ⟨b,rfl⟩ := Smooth.closed_point k p
    have hb : I ≤ RingHom.ker b.toRingHom := fun x hx => he b x hx
    exact hi.ge.trans (Ideal.mul_mono hb le_rfl)
  exact (RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr hz

end IsoComm.V19.Hilb.Frame

