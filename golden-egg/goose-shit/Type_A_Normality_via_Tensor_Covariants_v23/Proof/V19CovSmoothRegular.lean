import Proof.V19CovSmoothLift
import Proof.V19CovFiberDiff
import Proof.V19DepthTensor
import Mathlib.RingTheory.Flat.Localization

/-!
# Local regular sequences cut out by the dual vector fields
-/

noncomputable section
namespace IsoComm.V19.Hilb.Smooth
open Module LinearMap IsLocalRing RingTheory.Sequence
open scoped Classical nonZeroDivisors
variable {k B K : Type*} [Field k] [CharZero k] [CommRing B] [Algebra k B]

omit [CharZero k] in
lemma stable (D : Derivation k B B) {s : Set B} (h : ∀ x ∈ s, D x = 0) :
    ∀ x ∈ Ideal.span s, D x ∈ Ideal.span s := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => rw [h _ hy]; exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a ha ih =>
    rw [smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ ha)

lemma regular [IsNoetherianRing B] {r : ℕ} (x : Fin r → B)
    (h : ∀ i, ∃ D : Derivation k B B, D (x i) = 1 ∧ ∀ j, j ≠ i → D (x j) = 0) :
    IsWeaklyRegular B (List.ofFn x) := by
  constructor
  intro i hi
  let j : Fin r := ⟨i,by simpa only [List.length_ofFn] using hi⟩
  obtain ⟨D,hD,hD'⟩ := h j
  let I := Ideal.ofList ((List.ofFn x).take i)
  have hI : ∀ y ∈ I, D y ∈ I := by
    apply stable
    intro y hy
    obtain ⟨t,ht,rfl⟩ := List.mem_take_iff_getElem.mp hy
    rw [List.getElem_ofFn]
    exact hD' _ (fun e => (Nat.ne_of_lt (lt_min_iff.mp ht).1) (congrArg Fin.val e))
  have he := Fiber.transverse_mod I D hI
    (show D (x j) - 1 ∈ I ⊔ Ideal.span {x j} by rw [hD,sub_self]; exact zero_mem _)
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem,List.getElem_ofFn,
    Ideal.smul_eq_mul,Ideal.mul_top]
  intro y hy
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (mem_nonZeroDivisors_iff_left.mp he)
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hy

variable [IsDomain B] [Algebra.FiniteType k B] [Field K] [Algebra k K] [Algebra B K]
  [IsScalarTower k B K]

set_option synthInstance.maxHeartbeats 100000 in
theorem local_depth (k K : Type*) [Field k] [CharZero k] [Field K] [Algebra k B]
    [Algebra.FiniteType k B] [Algebra k K] [Algebra B K] [IsScalarTower k B K]
    (hi : Function.Injective (algebraMap B K)) (p : Ideal B) [p.IsPrime]
    (d r : ℕ) (h₁ : ringKrullDim (B ⧸ p) + r < (d : WithBot ℕ∞))
    (h₂ : Module.Finite p.ResidueField (Derivation k B p.ResidueField) ∧
      finrank p.ResidueField (Derivation k B p.ResidueField) ≤ d)
    (h₃ : Module.Finite K (Derivation k B K) ∧ d ≤ finrank K (Derivation k B K)) :
    ∃ l : List (Localization.AtPrime p), l.length = r+1 ∧
      (∀ x ∈ l, x ∈ maximalIdeal (Localization.AtPrime p)) ∧
        IsWeaklyRegular (Localization.AtPrime p) l := by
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
  obtain ⟨t,x,ht,hx,hf⟩ := local_tests k p d r h₁ h₂.2
  have hs := dspan (C := C) x hx
  let T := LinearMap.pi (fun i => test k K (x i))
  have hinj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    exact fun D h => push_test hs D (congrFun h)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi,Fintype.card_fin] at hle
  obtain ⟨f,hi,hp⟩ := hf (h₃.2.trans hle)
  have hsurj : Function.Surjective T := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp hinj
    rw [finrank_pi,Fintype.card_fin]
    exact le_antisymm hle (ht.trans h₃.2)
  let y (i : Fin (r+1)) := algebraMap B C (x (f i))
  refine ⟨List.ofFn y,List.length_ofFn,?_,?_⟩
  · intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p _).mpr (hp i)
  · have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
    apply regular (k := k)
    intro i
    let z : Fin t → C := Pi.single (f i) 1
    obtain ⟨D,hD⟩ := hsurj (algebraMap C K ∘ z)
    obtain ⟨E,hE⟩ := localize_dual hs hi' D z (congrFun hD)
    refine ⟨E,?_,?_⟩
    · simp only [y,hE,z,Pi.single_eq_same]
    · intro j hji
      simp only [y,hE,z,Pi.single_eq_of_ne (hi.ne hji)]

end IsoComm.V19.Hilb.Smooth
