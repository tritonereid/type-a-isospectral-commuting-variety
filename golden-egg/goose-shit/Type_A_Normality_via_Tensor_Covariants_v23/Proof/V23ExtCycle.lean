import Proof.V23Torsion

/-! # Cycles in an injective resolution and annihilation of their Ext classes -/

noncomputable section
namespace IsoComm.V23.Support
open V19 V19.Hyper CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open DerivedCategory localCohomology Opposite CochainComplex.HomComplex
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
variable {R : Type} [CommRing R] (J : Ideal R) {M N : ModuleCat.{0} R}
  (I : InjectiveResolution M) (d : ℕ)

abbrev Cyc (N : ModuleCat.{0} R) :=
  LinearMap.ker (Linear.rightComp R N (I.cocomplex.d d (d+1)))

lemma cyc_iff (f : N ⟶ I.cocomplex.X d) :
    f ∈ Cyc I d N ↔ f ≫ I.cocomplex.d d (d+1) = 0 := Iff.rfl

def toExt (N : ModuleCat.{0} R) : Cyc I d N →ₗ[R] Ext N M d where
  toFun f := I.extMk f.val (d+1) rfl f.property
  map_add' f g := (I.add_extMk f.val g.val _ rfl f.property g.property).symm
  map_smul' r f := (I.smul_extMk r f.val _ rfl f.property).symm

lemma toExt_onto (N : ModuleCat.{0} R) : Function.Surjective (toExt I d N) := by
  intro z
  obtain ⟨f,hf,he⟩ := I.extMk_surjective z (d+1) rfl
  exact ⟨⟨f,hf⟩,he⟩

lemma degree_zero_ext (f : N ⟶ I.cocomplex.X 0)
    (hf : f ≫ I.cocomplex.d 0 1 = 0) :
    I.extMk f 1 rfl hf = 0 → f = 0 := by
  simp only [← I.extEquivCohomologyClass.apply_eq_iff_eq,
    I.extEquivCohomologyClass_extMk,I.extEquivCohomologyClass_zero,
    CohomologyClass.mk_eq_zero_iff]
  rw [Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ (-1) (by simp)]
  rintro ⟨g,hg⟩
  have hz : g = 0 := (I.cochainComplex.isZero_of_isStrictlyGE 0 (-1) (by decide)).eq_of_tgt _ _
  rw [hz,Limits.zero_comp] at hg
  rw [← cancel_mono (I.cochainComplexXIso 0 0 rfl).inv,Limits.zero_comp]
  exact hg.symm

theorem toExt_zero (x : Cyc I d N) :
    toExt I d N x = 0 ↔ ∃ g : N ⟶ I.cocomplex.X (d-1), g ≫ I.cocomplex.d (d-1) d = x.val := by
  cases d with
  | succ d => exact I.extMk_eq_zero_iff _ _ rfl x.property d rfl
  | zero =>
    constructor
    · intro h
      exact ⟨0,by rw [Limits.zero_comp]; exact (degree_zero_ext I x.val x.property h).symm⟩
    · rintro ⟨g,hg⟩
      have hd : I.cocomplex.d (0-1) 0 = 0 := I.cocomplex.shape _ _ (by simp)
      rw [hd,Limits.comp_zero] at hg
      rw [show x = 0 from Subtype.ext hg.symm,map_zero]

def preCycle {N' : ModuleCat.{0} R} (v : N' ⟶ N) (x : Cyc I d N) : Cyc I d N' :=
  ⟨v ≫ x.val,by rw [cyc_iff,Category.assoc,(cyc_iff I d _).mp x.property,Limits.comp_zero]⟩

theorem preCycle_ext {N' : ModuleCat.{0} R} (v : N' ⟶ N) (x : Cyc I d N) :
    (Ext.mk₀ v).comp (toExt I d N x) (zero_add _) = toExt I d N' (preCycle I d v x) :=
  I.mk₀_comp_extMk _ _ rfl x.property v

end IsoComm.V23.Support
