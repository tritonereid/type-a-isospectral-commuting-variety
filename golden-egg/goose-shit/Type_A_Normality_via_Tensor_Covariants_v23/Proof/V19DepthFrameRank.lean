import Proof.V19DepthFrameSmooth

/-! # Sharpness of every residue-field tangent bound -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

open Module LinearMap KaehlerDifferential

private theorem generic_lower (k K : Type*) [Field k] [Field K] {B : Type*} [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra k K] [Algebra B K] [IsScalarTower k B K] [Algebra.FiniteType k B]
    (hi : Function.Injective (algebraMap B K)) (p : Ideal B) [p.IsPrime] (d : ℕ)
    (h₂ : Module.Finite p.ResidueField (Derivation k B p.ResidueField) ∧
      finrank p.ResidueField (Derivation k B p.ResidueField) ≤ d)
    (h₃ : Module.Finite K (Derivation k B K) ∧ d ≤ finrank K (Derivation k B K)) :
    d ≤ finrank p.ResidueField (Derivation k B p.ResidueField) := by
  let C := Localization.AtPrime p
  have hloc (y : p.primeCompl) : IsUnit (algebraMap B K y.val) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hi).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp (p.primeCompl_le_nonZeroDivisors y.property)))
  let : Algebra C K := (IsLocalization.lift (S := C) hloc).toAlgebra
  have : IsScalarTower B C K :=
    .of_algebraMap_eq fun x => (IsLocalization.lift_eq (S := C) hloc x).symm
  have : Algebra.EssFiniteType B C := .of_isLocalization _ p.primeCompl
  have : Algebra.EssFiniteType k C := .comp k B C
  have : Algebra.FormallyEtale B C := .of_isLocalization p.primeCompl
  have := h₂.1
  have := h₃.1
  obtain ⟨t,x,ht,_,_,hx⟩ := select k p.ResidueField (Set.univ : Set B)
    (fun D h => Derivation.ext fun a => h a (Set.mem_univ _))
  have hs := dspan (C := C) x hx
  let T := LinearMap.pi (fun i => test k K (x i))
  have hinj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    exact fun D h => push_test hs D (congrFun h)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi,Fintype.card_fin] at hle

  exact h₃.2.trans (hle.trans ht)

variable {n m : ℕ} {S : Finset (Fin (count n m))}

theorem chart_lower (a : ↥S) (p : Ideal (A S)) [p.IsPrime] :
    Module.Finite p.ResidueField (Derivation ℂ (A S) p.ResidueField) ∧
    2*(m+n) ≤ finrank p.ResidueField (Derivation ℂ (A S) p.ResidueField) := by
  have := finite_type a
  exact ⟨(chart_bound a _).1,
    generic_lower ℂ (K n m) Subtype.val_injective p _ (chart_bound a _)
      ⟨(chart_bound a _).1,generic_rank a⟩⟩

end IsoComm.V19.Hilb.Frame

