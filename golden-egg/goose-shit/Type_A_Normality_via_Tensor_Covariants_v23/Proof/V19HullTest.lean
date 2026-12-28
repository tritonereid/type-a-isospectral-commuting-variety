import Proof.V19Hull
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Testing depth on prime cyclic modules

The source can be an arbitrary module with prescribed support.
Essential injective extensions allow dimension shifting while retaining
vanishing of the ordinary Hom groups with that support.
-/

noncomputable section
namespace IsoComm.V19.Hull
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
variable {R : Type} [CommRing R]

abbrev Mod (R : Type) [CommRing R] := ModuleCat.{0} R

variable {M I : Mod R}

lemma hom_zero (f : M ⟶ I) (hf : Mono f)
    (hess : ∀ x : I, x ≠ 0 → ∃ (a : R) (y : M), f y = a • x ∧ y ≠ 0)
    (N : Mod R) (h : ∀ (T : Mod R), Module.Finite R T → Module.support R T ⊆ Module.support R N →
      Subsingleton (Ext T M 0)) : Subsingleton (Ext N I 0) := by
  have hi : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp hf
  have hg (g : N →ₗ[R] I) : g = 0 := by
    apply LinearMap.ext
    intro x
    change g x = 0
    by_contra hx
    obtain ⟨a,y,hy,hn⟩ := hess _ hx
    let T := Submodule.span R {y}
    have ht : Module.support R T ⊆ Module.support R N := by
      intro p hp
      obtain ⟨t,ht⟩ := Module.mem_support_iff'.mp hp
      refine Module.mem_support_iff'.mpr ⟨x,fun r hr he => ht r hr ?_⟩
      apply Subtype.ext
      apply hi
      obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp t.property
      change f.hom (r • t.val) = f.hom 0
      have hy' : f.hom y = a • g x := hy
      rw [← hb,map_smul,map_smul,hy',smul_comm r b,smul_comm r a,
        ← map_smul,he,map_zero,smul_zero,smul_zero,map_zero]
    have : Subsingleton (Ext (ModuleCat.of R T) M 0) :=
      h _ (Module.Finite.span_singleton R y) ht
    have : Subsingleton (T →ₗ[R] M) :=
      ((Ext.addEquiv₀ (X:=ModuleCat.of R T) (Y:=M)).trans ModuleCat.homAddEquiv).symm.subsingleton
    exact hn (DFunLike.congr_fun (Subsingleton.elim T.subtype 0)
      (⟨y,Submodule.subset_span (Set.mem_singleton _)⟩ : T))
  have : Subsingleton (N →ₗ[R] I) := ⟨fun g l => (hg g).trans (hg l).symm⟩
  exact (Ext.addEquiv₀.trans ModuleCat.homAddEquiv).subsingleton

lemma finite_to_all (N : Mod R) (M : Mod R) (d : ℕ)
    (h : ∀ (T : Mod R), Module.Finite R T → Module.support R T ⊆ Module.support R N →
      ∀ i : ℕ, i < d → Subsingleton (Ext T M i)) :
    ∀ i : ℕ, i < d → Subsingleton (Ext N M i) := by
  induction d generalizing M with
  | zero => simp
  | succ d ih =>
    obtain ⟨I,hI,f,hf,hess⟩ := exists_hull M
    have him (T : Mod R) (hT : Module.support R T ⊆ Module.support R N) (i : ℕ) :
        Subsingleton (Ext T I i) := by
      cases i with
      | zero => exact hom_zero f hf hess T fun U hU hu => h U hU (hu.trans hT) 0 (Nat.succ_pos _)
      | succ j => exact Ext.subsingleton_of_injective T I j
    let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    have hs : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel f) }
    have ht : ∀ i : ℕ, i < d → Subsingleton (Ext N S.X₃ i) := by
      apply ih
      intro T hT hsub i hi
      apply subsingleton_of_forall_eq 0
      intro x
      obtain ⟨t,rfl⟩ := Ext.covariant_sequence_exact₃ T hs x rfl
        ((h T hT hsub (i+1) (by omega)).elim _ _)
      rw [(him T hsub i).elim t 0,Ext.zero_comp]
    intro i hi
    cases i with
    | zero =>
      have : Subsingleton (N →ₗ[R] I) :=
        have hzero := him N le_rfl 0
        ((Ext.addEquiv₀ (X:=N) (Y:=I)).trans ModuleCat.homAddEquiv).symm.subsingleton
      have hfi := (ModuleCat.mono_iff_injective f).mp hf
      have : Subsingleton (N →ₗ[R] M) :=
        ⟨fun x y => LinearMap.ext fun t => hfi
          (DFunLike.congr_fun (Subsingleton.elim (f.hom.comp x) (f.hom.comp y)) t)⟩
      exact (Ext.addEquiv₀.trans ModuleCat.homAddEquiv).subsingleton
    | succ j =>
      apply subsingleton_of_forall_eq 0
      intro x
      obtain ⟨y,rfl⟩ := Ext.covariant_sequence_exact₁ N hs x ((him N le_rfl _).elim _ _) rfl
      rw [(ht j (by omega)).elim y 0,Ext.zero_comp]

end IsoComm.V19.Hull

