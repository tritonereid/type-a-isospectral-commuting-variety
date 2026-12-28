import Proof.V23Division
import Proof.V23Sections

/-! # Extending a section from a principal open while keeping its zeros -/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PrimeSpectrum
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable {R : CommRingCat.{0}} [IsNoetherianRing R] (M : ModuleCat.{0} R) [Injective M]

open TopologicalSpace

omit [IsNoetherianRing R] in
lemma any_open (U : (Spec R).Opens) : ∃ J : Ideal R, U = apart J := by
  let V : Opens (PrimeSpectrum R) := U
  refine ⟨vanishingIdeal (V : Set (PrimeSpectrum R))ᶜ,Opens.ext ?_⟩
  change (V : Set (PrimeSpectrum R)) = (zeroLocus ((vanishingIdeal
    (V : Set (PrimeSpectrum R))ᶜ) : Set R))ᶜ
  rw [zeroLocus_vanishingIdeal_eq_closure,(show IsClosed (V : Set (PrimeSpectrum R))ᶜ from V.2.isClosed_compl).closure_eq,compl_compl]

theorem basic_extend (U : (Spec R).Opens) (r : R) (x : Sec M (basicOpen r))
    (h : ∀ p : PrimeSpectrum R, p ∈ U → ∀ hp : p ∈ basicOpen r,
      germ M (basicOpen r) p hp x = 0) :
    ∃ y : M, tilde.toOpen M (basicOpen r) y = x ∧ tilde.toOpen M U y = 0 := by
  obtain ⟨J,rfl⟩ := any_open U
  obtain ⟨⟨z,s⟩,he⟩ := IsLocalizedModule.surj (Submonoid.powers r)
    (tilde.toOpen M (basicOpen r)).hom x
  obtain ⟨m,hm⟩ := s.property
  change s.val • x = tilde.toOpen M (basicOpen r) z at he
  rw [← hm] at he
  have hz : z ∈ (J * Ideal.span {r}).primaryComponent M := by
    rw [← kernel_restriction]
    apply (restrict_iff _ M z).mpr
    intro p hp
    have hu : p ∈ apart J := fun h => hp (Ideal.mul_le_left.trans h)
    have hr : p ∈ basicOpen r := fun h =>
      hp (Ideal.mul_le_right.trans ((Ideal.span_singleton_le_iff_mem _).mpr h))
    rw [← germ_global M (basicOpen r) z p hr,← he,map_smul,h p hu hr,smul_zero]
  obtain ⟨k,hk⟩ := (mem_torsion _ z).mp hz
  obtain ⟨y,l,hy,hey⟩ := division M (J ^ k) z r k m fun a ha => hk _ (by
    rw [mul_pow];exact Ideal.mul_mem_mul ha
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self r) _))
  refine ⟨y,?_,?_⟩
  · apply IsLocalizedModule.smul_injective (tilde.toOpen M (basicOpen r)).hom
      (⟨r^(l+m),l+m,rfl⟩ : Submonoid.powers r)
    change r^(l+m) • tilde.toOpen M (basicOpen r) y = r^(l+m) • x
    rw [← map_smul,hey,map_smul,← he,pow_add,mul_smul]
  · change y ∈ LinearMap.ker (restrict J M).hom
    rw [kernel_restriction]
    exact (mem_torsion J y).mpr ⟨k,hy⟩

end IsoComm.V23.Support
