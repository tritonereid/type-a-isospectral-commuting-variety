import Proof.V23MathLocal
import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-! # The functor of sections killed by powers of the support ideal -/

noncomputable section
namespace IsoComm.V23.Support
open V19 V19.Hyper CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open DerivedCategory localCohomology Opposite
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
variable {R : Type} [CommRing R]

variable (J : Ideal R)

def torsion : ModuleCat.{0} R ⥤ ModuleCat.{0} R where
  obj M := ModuleCat.of R (J.primaryComponent M)
  map f := ModuleCat.ofHom (Ideal.primaryComponent.map J f.hom)
  map_id M := by ext x; rfl
  map_comp f g := by ext x; rfl

instance torsion_additive : (torsion J).Additive where
  map_add := by intros; ext x; rfl

lemma mem_torsion {M : ModuleCat.{0} R} (x : M) :
    x ∈ J.primaryComponent M ↔ ∃ k : ℕ, ∀ r ∈ J ^ k, r • x = 0 := by
  simp only [Ideal.primaryComponent_mem,Submodule.mem_torsionBySet_iff,
    SetLike.coe_sort_coe, Subtype.forall]

abbrev seed (k : Ix) : thick J k := Ideal.Quotient.mk (J ^ k.unop.unop) (1 : R)

variable {M N : ModuleCat.{0} R} {k : Ix}

lemma spread (r : R) : r • seed J k = Ideal.Quotient.mk (J ^ k.unop.unop) r := by
  change algebraMap R (R ⧸ (J ^ k.unop.unop)) r * Ideal.Quotient.mk _ 1 = _
  rw [map_one,mul_one]
  rfl

lemma on_seed {f g : thick J k ⟶ M} (h : f (seed J k) = g (seed J k)) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective (I := J ^ k.unop.unop) x
  change f x = g x
  rw [← hr,← spread J,map_smul,map_smul,h]

def atSeed (k : Ix) (M : ModuleCat.{0} R) :
    (thick J k ⟶ M) →ₗ[R] (torsion J).obj M where
  toFun f := ⟨f (seed J k), (mem_torsion J _).mpr ⟨k.unop.unop,fun r hr => by
    rw [← map_smul,spread J,(Ideal.Quotient.eq_zero_iff_mem).mpr hr,map_zero]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma atSeed_inj : Function.Injective (atSeed J k M) :=
  fun _ _ h => on_seed J (congrArg (fun z : ↥(J.primaryComponent M) => z.val) h)

lemma atSeed_post (f : thick J k ⟶ M) (g : M ⟶ N) :
    (torsion J).map g (atSeed J k M f) = atSeed J k N (f ≫ g) := rfl

lemma atSeed_cover {l : Ix} (f : thick J k ⟶ M) (v : k ⟶ l) :
    atSeed J l M (cover J v ≫ f) = atSeed J k M f := rfl

lemma atSeed_surj (x : (torsion J).obj M) :
    ∃ (k : Ix) (f : thick J k ⟶ M), atSeed J k M f = x := by
  obtain ⟨x,hx⟩ := x
  obtain ⟨t,ht⟩ := (mem_torsion J x).mp hx
  let f : (R ⧸ (J ^ t)) →ₗ[R] M :=
    (J ^ t).liftQ (LinearMap.toSpanSingleton R M x) (fun r hr => ht r hr)
  refine ⟨op (op t),ModuleCat.ofHom f,Subtype.ext ?_⟩
  exact one_smul R x

end IsoComm.V23.Support
