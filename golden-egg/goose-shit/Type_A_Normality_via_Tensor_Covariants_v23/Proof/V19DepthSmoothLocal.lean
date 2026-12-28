import Proof.V19CovSmooth
import Mathlib.RingTheory.LocalProperties.Projective

/-! # Projectivity from the exact tangent bound on the invariant charts -/

noncomputable section
namespace IsoComm.V19.Hilb.Smooth
open Module LinearMap KaehlerDifferential
open scoped Classical

theorem regular_basis (k K : Type*) [Field k] [Field K] {B : Type*} [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra k K] [Algebra B K] [IsScalarTower k B K] [Algebra.FiniteType k B]
    (hi : Function.Injective (algebraMap B K)) (p : Ideal B) [p.IsPrime] (d : ℕ)
    (h₂ : Module.Finite p.ResidueField (Derivation k B p.ResidueField) ∧
      finrank p.ResidueField (Derivation k B p.ResidueField) ≤ d)
    (h₃ : Module.Finite K (Derivation k B K) ∧ d ≤ finrank K (Derivation k B K)) :
    Nonempty (Basis (Fin d) (Localization.AtPrime p) Ω[Localization.AtPrime p⁄k]) := by
  let C := Localization.AtPrime p
  have hloc (y : p.primeCompl) : IsUnit (algebraMap B K y.val) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hi).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp (p.primeCompl_le_nonZeroDivisors y.property)))
  let : Algebra C K := (IsLocalization.lift (S := C) hloc).toAlgebra
  have : IsScalarTower B C K :=
    .of_algebraMap_eq fun x => (IsLocalization.lift_eq (S := C) hloc x).symm
  have hi' : Function.Injective (algebraMap C K) :=
    (IsLocalization.lift_injective_iff hloc).mpr fun x y =>
      (IsLocalization.injective C p.primeCompl_le_nonZeroDivisors).eq_iff.trans hi.eq_iff.symm
  have : Algebra.EssFiniteType B C := .of_isLocalization _ p.primeCompl
  have : Algebra.EssFiniteType k C := .comp k B C
  have : Algebra.FormallyEtale B C := .of_isLocalization p.primeCompl
  have := h₂.1
  have := h₃.1
  obtain ⟨t,x,ht,_,_,hx⟩ := select k p.ResidueField (Set.univ : Set B)
    (fun D h => Derivation.ext fun a => h a (Set.mem_univ _))
  replace ht := ht.trans h₂.2
  have hs := dspan (C := C) x hx
  let T := LinearMap.pi (fun i => test k K (x i))
  have hinj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    exact fun D h => push_test hs D (congrFun h)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi,Fintype.card_fin] at hle

  have hsurj : Function.Surjective T := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp hinj
    rw [finrank_pi,Fintype.card_fin]
    exact le_antisymm hle (ht.trans h₃.2)

  have ht' : t = d := le_antisymm ht (h₃.2.trans hle)
  subst t
  refine ⟨Basis.mk ?_ hs.ge⟩
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  let z : Fin d → C := Pi.single i 1
  obtain ⟨E,hE⟩ := hsurj (algebraMap C K ∘ z)
  obtain ⟨F,hF⟩ := localize_dual hs hi' E z (congrFun hE)
  have h := congrArg F.liftKaehlerDifferential hg
  simpa only [map_sum,map_zero,map_smul,Derivation.liftKaehlerDifferential_comp_D,
    hF,z,Pi.single_apply,smul_eq_mul,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] using h

variable {n m : ℕ} {S : Finset (Fin (count n m))}

theorem chart_basis (a : ↥S) (p : Ideal (A S)) [p.IsPrime] :
    Nonempty (Basis (Fin (2*(m+n))) (Localization.AtPrime p)
      Ω[Localization.AtPrime p⁄ℂ]) := by
  have := finite_type a
  exact regular_basis ℂ (K n m) Subtype.val_injective p _ (chart_bound a _)
    ⟨(chart_bound a _).1,generic_rank a⟩

theorem chart_projective (a : ↥S) : Module.Projective (A S) Ω[A S⁄ℂ] := by
  have := finite_type a
  have : IsNoetherianRing (A S) := Algebra.FiniteType.isNoetherianRing ℂ (A S)
  have := Module.finitePresentation_of_finite (A S) Ω[A S⁄ℂ]
  apply Module.projective_of_localization_maximal' (fun p _ => Localization.AtPrime p)
    (fun p _ => Ω[Localization.AtPrime p⁄ℂ])
    (fun p _ => KaehlerDifferential.map ℂ ℂ (A S) (Localization.AtPrime p))
  intro p hp
  have := Module.Free.of_basis (chart_basis a p).some
  infer_instance

end IsoComm.V19.Hilb.Smooth
