import Proof.V23SupportKernel

/-! # Germs locally supported on a closed subset, Definition 4.4 -/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open V19 V19.Hyper TopCat StructureSheaf PrimeSpectrum
open scoped IsoComm.V23.Affine Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
attribute [local instance] HasDerivedCategory.standard
variable {R : CommRingCat.{0}} (J : Ideal R) (M : ModuleCat.{0} R) (p : PrimeSpectrum R)

abbrev atIdeal := J.map (algebraMap R (Localization.AtPrime p.asIdeal))

def hasSupport (y : Affine.fiber p M) : Prop :=
  ∃ (U : (Spec R).Opens) (hp : p ∈ U) (x : Sec M U),
    germ M U p hp x = y ∧
    res M (show U ⊓ apart J ≤ U from inf_le_left) x = 0

lemma germ_unit (s : R) (hs : s ∉ p.asIdeal) (z : Affine.fiber p M) :
    s • z = 0 ↔ z = 0 := by
  rw [← Affine.stalk_scalar]
  exact (IsLocalization.map_units (Localization.AtPrime p.asIdeal)
    (⟨s,hs⟩ : p.asIdeal.primeCompl)).smul_eq_zero

def localTorsion : Submodule (Localization.AtPrime p.asIdeal) (Affine.fiber p M) :=
  Ideal.primaryComponent _ (atIdeal J p)

lemma local_member (y : Affine.fiber p M) :
    y ∈ localTorsion J M p ↔ ∃ k : ℕ, ∀ r ∈ J ^ k, r • y = 0 := by
  rw [localTorsion,← show y ∈ (atIdeal J p).primaryComponent
    (ModuleCat.of (Localization.AtPrime p.asIdeal) (Affine.fiber p M)) ↔ y ∈ (atIdeal J p).primaryComponent
      (Affine.fiber p M) from Iff.rfl,mem_torsion]
  apply exists_congr
  intro k
  let A := Localization.AtPrime p.asIdeal
  let ann : Ideal A := (LinearMap.toSpanSingleton A (Affine.fiber p M) y).ker
  change (atIdeal J p) ^ k ≤ ann ↔ _
  rw [atIdeal,← Ideal.map_pow,Ideal.map_le_iff_le_comap]
  change (∀ ⦃r : R⦄, r ∈ J ^ k → algebraMap R A r • y = 0) ↔ _
  exact ⟨fun h r hr => (Affine.stalk_scalar p M r y).symm.trans (h hr),
    fun h _ hr => (Affine.stalk_scalar p M _ y).trans (h _ hr)⟩

lemma basic_shrink (U : (Spec R).Opens) (hp : p ∈ U) :
    ∃ f : R, f ∉ p.asIdeal ∧ basicOpen f ≤ U := by
  obtain ⟨_,⟨f,rfl⟩,h₁,h₂⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens
    |>.exists_subset_of_mem_open hp U.2
  exact ⟨f,h₁,h₂⟩

lemma germ_vanish {U : (Spec R).Opens} {x : Sec M U}
    (hx : res M (show U ⊓ apart J ≤ U from inf_le_left) x = 0)
    (hp : p ∈ U) (hj : ¬ J ≤ p.asIdeal) : germ M U p hp x = 0 := by
  have h := germ_res M (show U ⊓ apart J ≤ U from inf_le_left) x p ⟨hp,hj⟩
  rw [hx,map_zero] at h
  exact h.symm

theorem hasSupport_torsion [IsNoetherianRing R] (y : Affine.fiber p M)
    (hy : hasSupport J M p y) : y ∈ localTorsion J M p := by
  obtain ⟨U,hp,x,rfl,hx⟩ := hy
  obtain ⟨f,hf,hU⟩ := basic_shrink p U hp
  obtain ⟨⟨z,s⟩,he⟩ := IsLocalizedModule.surj (Submonoid.powers f)
    (tilde.toOpen M (basicOpen f)).hom (res M hU x)
  change s.val • res M hU x = tilde.toOpen M (basicOpen f) z at he
  have hg (q : PrimeSpectrum R) (hq : f ∉ q.asIdeal) :
      s.val • germ M U q (hU hq) x = tilde.toStalk M q z := by
    rw [← germ_res M hU x q hq,← map_smul,he,germ_global]
  have hz : z ∈ (J * Ideal.span {f}).primaryComponent M := by
    rw [← kernel_restriction]
    apply (restrict_iff _ M z).mpr
    intro q hq
    have hqf : f ∉ q.asIdeal := fun h =>
      hq (Ideal.mul_le_right.trans ((Ideal.span_singleton_le_iff_mem _).mpr h))
    rw [← hg q hqf,germ_vanish J M q hx _ (fun h => hq (Ideal.mul_le_left.trans h)),smul_zero]
  obtain ⟨a,ha⟩ := (mem_torsion _ z).mp hz
  refine (local_member _ _ _ _).mpr ⟨a,fun r hr => ?_⟩
  have hs : s.val ∉ p.asIdeal := by
    obtain ⟨b,hb⟩ := s.property
    rw [← hb]
    exact fun h => hf (p.isPrime.mem_of_pow_mem b h)
  apply (germ_unit M p s.val hs _).mp
  rw [smul_comm, hg p hf]
  apply (germ_unit M p (f^a) (fun h => hf (p.isPrime.mem_of_pow_mem _ h)) _).mp
  rw [← mul_smul,← map_smul,ha, map_zero]
  rw [mul_pow,mul_comm (f^a)]
  exact Ideal.mul_mem_mul hr (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self f) _)

end IsoComm.V23.Support
