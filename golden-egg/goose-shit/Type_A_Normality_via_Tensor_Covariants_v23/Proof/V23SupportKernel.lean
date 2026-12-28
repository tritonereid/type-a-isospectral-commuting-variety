import Proof.V23TorsionColim
import Proof.V23GermRing

/-! # The support functor as an actual kernel of restriction -/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open V19 V19.Hyper TopCat StructureSheaf PrimeSpectrum
open scoped IsoComm.V23.Affine Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000
attribute [local instance] HasDerivedCategory.standard
variable {R : CommRingCat.{0}} (J : Ideal R) (M : ModuleCat.{0} R)

abbrev apart : (Spec R).Opens :=
  ⟨(zeroLocus (J : Set R))ᶜ,(isClosed_zeroLocus _).isOpen_compl⟩

lemma mem_apart (p : PrimeSpectrum R) : p ∈ apart J ↔ ¬ J ≤ p.asIdeal := Iff.rfl

abbrev Sec (U : (Spec R).Opens) :=
  (modulesSpecToSheaf.obj (tilde M)).presheaf.obj (.op U)

def res {U V : (Spec R).Opens} (h : V ≤ U) : Sec M U ⟶ Sec M V :=
  (modulesSpecToSheaf.obj (tilde M)).presheaf.map (homOfLE h).op

def germ (U : (Spec R).Opens) (p : PrimeSpectrum R) (hp : p ∈ U) :
    Sec M U →ₗ[R] Affine.fiber p M where
  toFun x := (tilde M).presheaf.germ U p hp x
  map_add' x y := map_add ((tilde M).presheaf.germ U p hp).hom x y
  map_smul' r x := Affine.germ_scalar p U hp r x

lemma germ_res {U V : (Spec R).Opens} (h : V ≤ U) (x : Sec M U)
    (p : PrimeSpectrum R) (hp : p ∈ V) :
    germ M V p hp (res M h x) = germ M U p (h hp) x :=
  Presheaf.germ_res_apply (tilde M).presheaf (homOfLE h) p hp x

lemma germ_global (U : (Spec R).Opens) (x : M) (p : PrimeSpectrum R) (hp : p ∈ U) :
    germ M U p hp (tilde.toOpen M U x) = tilde.toStalk M p x :=
  germ_res M (show U ≤ ⊤ from le_top) (tilde.toOpen M ⊤ x) p hp

lemma section_zero (U : (Spec R).Opens) (x : Sec M U) :
    x = 0 ↔ ∀ (p : PrimeSpectrum R) (hp : p ∈ U), germ M U p hp x = 0 := by
  refine ⟨fun h p hp => by rw [h,map_zero],fun h => ?_⟩
  let F : TopCat.Sheaf AddCommGrpCat.{0} (PrimeSpectrum.Top R) :=
    ⟨(tilde M).presheaf,(tilde M).isSheaf⟩
  exact Presheaf.section_ext F U x 0 fun p hp =>
    (h p hp).trans (map_zero (germ M U p hp)).symm

def restrict : M ⟶ Sec M (apart J) :=
  tilde.toOpen M ⊤ ≫ res M (show apart J ≤ ⊤ from le_top)

lemma zero_at (x : M) (p : PrimeSpectrum R) :
    tilde.toStalk M p x = 0 ↔ ∃ s : R, s ∉ p.asIdeal ∧ s • x = 0 := by
  have h := IsLocalizedModule.eq_zero_iff p.asIdeal.primeCompl (tilde.toStalk M p).hom (m := x)
  exact h.trans ⟨fun ⟨s,hs⟩ => ⟨s.val,s.property,hs⟩,
    fun ⟨s,h,hs⟩ => ⟨⟨s,h⟩,hs⟩⟩

lemma restrict_iff (x : M) :
    restrict J M x = 0 ↔ ∀ p : PrimeSpectrum R, ¬ J ≤ p.asIdeal → tilde.toStalk M p x = 0 := by
  change tilde.toOpen M (apart J) x = 0 ↔ _
  rw [section_zero]
  simp only [germ_global,mem_apart]

theorem kernel_restriction [IsNoetherianRing R] :
    LinearMap.ker (restrict J M).hom = J.primaryComponent M := by
  ext x
  change restrict J M x = 0 ↔ _
  rw [restrict_iff,mem_torsion]
  constructor
  · intro h
    let A : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R M x)
    have hj : J ≤ A.radical := by
      rw [Ideal.radical_eq_sInf]
      apply le_sInf
      rintro P ⟨hP,hprime⟩
      by_contra hn
      obtain ⟨s,hs,he⟩ := (zero_at M x ⟨P,hprime⟩).mp (h ⟨P,hprime⟩ hn)
      exact hs (hP he)
    exact Ideal.exists_pow_le_of_le_radical_of_fg hj (IsNoetherian.noetherian J)
  · rintro ⟨k,hk⟩ p hp
    rw [zero_at]
    obtain ⟨s,hs,hs'⟩ := Set.not_subset.mp (show ¬ (J : Set R) ⊆ p.asIdeal from hp)
    exact ⟨s^k,fun h => hs' (p.isPrime.mem_of_pow_mem k h), hk _ (Ideal.pow_mem_pow hs _)⟩

end IsoComm.V23.Support
