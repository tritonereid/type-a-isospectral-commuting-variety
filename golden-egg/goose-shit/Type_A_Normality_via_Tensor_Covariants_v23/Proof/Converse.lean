import Proof.Residue
import Proof.ThroughThree

/-!
# Extension of regular functions detects normality

First a converse to the fraction-field construction in Statement. Then the
independent regularity argument on clusters gives the reverse implication
from GL extension to both normality assertions, at every positive rank.
-/

noncomputable section
open TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
namespace IsoComm

section
variable {A : Type*} [CommRing A] [IsDomain A] {ι : Type*} [Finite ι]

local notation "Sec(" U ")" => (Functor.obj (ObjectProperty.FullSubcategory.obj
  (structureSheafInType A A))) (op U)

theorem global_of_fraction {U : Opens (PrimeSpectrum A)}
    (hU : (⊥ : PrimeSpectrum A) ∈ U)
    (h : Function.Surjective ((Spec.structureSheaf A).obj.map
      (homOfLE (show U ≤ ⊤ from le_top)).op)) (z : FractionRing A)
    (hz : ∀ x : U, ∃ s : A, s ∉ x.val.asIdeal ∧ ∃ r : A,
      algebraMap A (FractionRing A) s * z = algebraMap A (FractionRing A) r) :
    ∃ a : A, algebraMap A (FractionRing A) a = z := by
  let φ := algebraMap A (FractionRing A)
  have hf : Function.Injective φ := IsFractionRing.injective _ _
  choose s hs r hr using hz
  have he (x y : U) : s x * r y = s y * r x := by
    apply hf
    rw [map_mul,map_mul]
    unfold φ
    rw [← hr,← hr,mul_left_comm]
  let σ : Sec(U) := by
    refine ⟨fun x => LocalizedModule.mk (r x) ⟨s x,hs x⟩,?_⟩
    intro x
    let V := U ⊓ PrimeSpectrum.basicOpen (s x)
    have i : V ≤ U := inf_le_left
    refine ⟨V,⟨x.property, (PrimeSpectrum.mem_basicOpen _ _).mpr (hs x)⟩,homOfLE i,r x,s x,?_⟩
    intro y
    refine ⟨(PrimeSpectrum.mem_basicOpen _ _).mp y.property.2,?_⟩
    exact LocalizedModule.mk_eq.mpr ⟨1, by simp only [one_smul,Submonoid.smul_def,smul_eq_mul]; exact he x _⟩
  obtain ⟨w,hw⟩ := h σ
  have ht : Function.Bijective (algebraMap A Sec(⊤)) :=
    StructureSheaf.algebraMap_obj_top_bijective
  obtain ⟨a,rfl⟩ := ht.surjective w
  change algebraMap A Sec(U) a = σ at hw
  let x : U := ⟨⊥,hU⟩
  have hc := congrArg (fun u : Sec(U) => u.val x) hw
  have h1 : (1 : A) ∉ x.val.asIdeal := Ideal.one_notMem _
  change (LocalizedModule.mk a ⟨1,h1⟩ : LocalizedModule x.val.asIdeal.primeCompl A)
    = LocalizedModule.mk (r x) ⟨s x,hs x⟩ at hc
  obtain ⟨⟨t,ht'⟩,heq⟩ := LocalizedModule.mk_eq.mp hc
  have htn : t ≠ 0 := fun e => ht' (by rw [e]; exact Ideal.zero_mem _)
  have hsn : s x ≠ 0 := fun e => hs x (by rw [e]; exact Ideal.zero_mem _)
  have he' : s x * a = r x := by
    change t * (s x * a) = t * (1 * r x) at heq
    simpa using mul_left_cancel₀ htn heq
  refine ⟨a,mul_left_cancel₀ (show φ (s x) ≠ 0 by rw [← map_zero φ]; exact hf.ne hsn) ?_⟩
  unfold φ
  rw [hr,← map_mul,he']

theorem fractions_of_extension {a b : ι → A} (ha : Function.Injective a)
    (h : Extension a b) (z : FractionRing A) (hz : RegularOn (noTriple a b) z) :
    ∃ r : A, algebraMap A (FractionRing A) r = z := by
  have hu : (⊥ : PrimeSpectrum A) ∈ noTripleOpen a b := by
    intro i j k hij _ _ hp
    exact hij (ha (sub_eq_zero.mp (Ideal.mem_bot.mp hp.1)))
  exact global_of_fraction hu h.surjective z fun x => hz _ x.val.isPrime x.property

end

variable {n : ℕ}

theorem normal_of_extension (h : Extension (@eigA n) (@eigB n)) :
    IsIntegrallyClosed (Coord n) := by
  apply (isIntegrallyClosed_iff (Rat n)).mpr
  intro z hz
  exact fractions_of_extension (eigA_injective n) h z (Chart.regular_no_three (n := n) ⟨z,hz⟩)

theorem main_iff_extension (hn : 0 < n) :
    Main n ↔ Extension (@eigA n) (@eigB n) :=
  ⟨fun h => h.2.2.1, fun h => (main_iff_normal hn).mpr (normal_of_extension h)⟩

theorem main_iff_four (hn : 0 < n) : Main n ↔
    ∀ z : Rat n, RegularOn (@clusterOpen n 3) z →
      ∃ a : Coord n, algebraMap (Coord n) (Rat n) a = z := by
  rw [main_iff_normal hn]
  constructor
  · intro h z hz
    exact regular_of_normal z fun P hp hP =>
      hz P hp (clusterOpen_mono (small_of_noTriple P hP) (by decide))
  · intro h
    apply (isIntegrallyClosed_iff (Rat n)).mpr
    intro z hz
    exact h z (Chart.regular_no_four (n := n) ⟨z,hz⟩)

theorem theorem11_iff_extension : Theorem11 ↔
    ∀ n, 3 < n → Extension (@eigA n) (@eigB n) := by
  refine ⟨fun h n hn => (h n (by omega)).2.2.1, ?_⟩
  intro h n hn
  rcases le_or_gt n 3 with hs|hs
  · exact through_three hn hs
  exact (main_iff_extension hn).mpr (h n hs)

end IsoComm
