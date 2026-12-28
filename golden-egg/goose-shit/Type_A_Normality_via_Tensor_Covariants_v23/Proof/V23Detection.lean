import Proof.V23Transition
import Proof.V19Radical

/-! # Detecting the depth of a finite module by its local cohomology -/

noncomputable section
namespace IsoComm.V23.Support
open V19 V19.Hyper CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open DerivedCategory localCohomology Opposite
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R]
set_option maxHeartbeats 420000

def cover (J : Ideal R) {i j : (ℕᵒᵖ)ᵒᵖ} (f : i ⟶ j) : thick J j ⟶ thick J i :=
  (ringModIdeals (idealPowersDiagram J)).map f.unop

instance cover_epi (J : Ideal R) {i j : (ℕᵒᵖ)ᵒᵖ} (f : i ⟶ j) : Epi (cover J f) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro x
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective (I := J ^ i.unop.unop) x
  exact ⟨Ideal.Quotient.mk _ t, rfl⟩

lemma cover_kernel (J : Ideal R) {i j : (ℕᵒᵖ)ᵒᵖ} (f : i ⟶ j) :
    J ≤ (Module.annihilator R ↥(kernel (cover J f))).radical := by
  intro t ht
  refine ⟨j.unop.unop, Module.mem_annihilator.mpr fun x => ?_⟩
  let u := kernel.ι (cover J f)
  apply (ModuleCat.mono_iff_injective u).mp inferInstance
  rw [map_smul,map_zero]
  have hm : t ^ j.unop.unop ∈ Module.annihilator R (R ⧸ J ^ j.unop.unop) := by
    rw [Ideal.annihilator_quotient]
    exact Ideal.pow_mem_pow ht _
  exact Module.mem_annihilator.mp hm (u x)

lemma detects (J : Ideal R) {d : ℕ} {K : D R} (h : LowerBound J d K)
    (hz : IsZero (localH J d K)) :
    Subsingleton (Q.obj (single d (ringQuot J)) ⟶ K) := by
  let i := op (op (1:ℕ))
  have hi : thick J i = ringQuot J := by
    change ModuleCat.of R (R ⧸ J ^ 1) = _
    rw [pow_one]
  rw [← hi]
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨j,f,hf⟩ := eventual_zero J d K hz i x
  exact cancel_cover (cover J f) (h _ (cover_kernel J f) (d-1) (by omega)) x hf

variable [IsLocalRing R] [IsNoetherianRing R] (J : Ideal R) (hj : J ≠ ⊤)
    (M : ModuleCat.{0} R) [Module.Finite R M]
include hj

theorem annihilator_test (N : ModuleCat.{0} R) (h : J ≤ (Module.annihilator R N).radical) :
    J.depth M ≤ N.depth M := by
  rcases subsingleton_or_nontrivial M with hs|hs
  · rw [ModuleCat.depth_eq_top_of_subsingleton]
    exact le_top
  rw [IsLocalRing.ideal_depth_eq_sSup_length_isRegular J hj M]
  apply sSup_le
  rintro _ ⟨rs,hr,hmem,rfl⟩
  exact radical_depth N M rs (fun a ha => h (hmem a ha)) hr.toIsWeaklyRegular

theorem lower {d : ℕ} (h : (d : ℕ∞) ≤ J.depth M) :
    LowerBound J d (Q.obj (single 0 M)) := by
  intro N hN a ha
  by_cases hneg : a < 0
  · exact subsingleton_hom_of_isStrictlyLE_of_isStrictlyGE (single a N) (single 0 M) a 0 hneg
  exact single_test a 0 a.toNat (by omega) N M (ModuleCat.subsingleton_ext_of_lt_depth
    (lt_of_lt_of_le (Nat.cast_lt.mpr (show a.toNat < d by omega))
      (le_trans h (annihilator_test J hj M N hN))))

omit hj [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M] in
lemma depth_quot : J.depth M = (ringQuot J).depth M :=
  ModuleCat.depth_eq_of_linearEquiv (Shrink.linearEquiv R (R ⧸ J)) (LinearEquiv.refl R M)

theorem criterion (d : ℕ) :
    (d : ℕ∞) ≤ J.depth M ↔
    ∀ a : ℤ, a < d → IsZero (localH J a (Q.obj (single 0 M))) := by
  refine ⟨fun hd => (lower J hj M hd).vanish,?_⟩
  induction d with
  | zero => simp
  | succ d ih =>
    intro hz
    have hd := ih fun a ha => hz a (by omega)
    have he := detects J (lower J hj M hd) (hz d (by omega))
    rw [depth_quot] at hd ⊢
    apply le_sSup
    intro i hi
    have hi' : i < d+1 := Nat.cast_lt.mp hi
    rcases (Nat.lt_succ_iff.mp hi').eq_or_lt with rfl | hlt
    · exact (single_ext_iff _ _ _).mp he
    · exact ModuleCat.subsingleton_ext_of_lt_depth (lt_of_lt_of_le (Nat.cast_lt.mpr hlt) hd)

end IsoComm.V23.Support
