import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# A termwise bound on derived Hom

The test object is a module in cohomological degree a. Removing the
bottom term of the target gives a short exact sequence of complexes.
After finitely many such steps the canonical t-structure gives vanishing.
No finiteness condition on the modules of the target is needed.
-/

noncomputable section
namespace IsoComm.V19.Hyper
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Pretriangulated
open DerivedCategory

universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C]

abbrev single (a : ℤ) (N : C) :=
  (HomologicalComplex.single C (.up ℤ) a).obj N

variable (K : CochainComplex C ℤ) (k : ℤ) [K.IsStrictlyGE k]

def lower : K ⟶ single k (K.X k) :=
  HomologicalComplex.mkHomToSingle (𝟙 _) fun i hi => by
    change i + 1 = k at hi
    exact (K.isZero_of_isStrictlyGE k i (by omega)).eq_of_src _ _

instance : IsIso ((lower K k).f k) := by
  rw [lower,HomologicalComplex.mkHomToSingle_f,Category.id_comp]
  infer_instance

instance : Epi (lower K k) := by
  apply HomologicalComplex.epi_of_epi_f
  intro i
  by_cases h : i = k
  · subst i; infer_instance
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) k (K.X k) i h).epi _

abbrev tail := kernel (lower K k)

abbrev lowerSeq : ShortComplex (CochainComplex C ℤ) :=
  .mk (kernel.ι (lower K k)) (lower K k) (kernel.condition _)

lemma lower_exact : (lowerSeq K k).ShortExact := by
  exact ShortComplex.ShortExact.mk (ShortComplex.exact_of_f_is_kernel (lowerSeq K k)
    (kernelIsKernel (lower K k)))

def tailIso (i : ℤ) (hi : i ≠ k) : (tail K k).X i ≅ K.X i := by
  let F := HomologicalComplex.eval C (.up ℤ) i
  have hz : F.map (lower K k) = 0 :=
    (HomologicalComplex.isZero_single_obj_X (.up ℤ) k (K.X k) i hi).eq_of_tgt _ _
  have : IsIso (kernel.ι (F.map (lower K k))) := kernel.ι_of_zero hz
  exact PreservesKernel.iso F (lower K k) ≪≫ asIso (kernel.ι _)

instance tail_bound : (tail K k).IsStrictlyGE (k+1) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  by_cases h : i = k
  · subst i
    let F := HomologicalComplex.eval C (.up ℤ) k
    have : IsIso (F.map (lower K k)) := by change IsIso ((lower K k).f k); infer_instance
    exact (isZero_zero C).of_iso
      (PreservesKernel.iso F (lower K k) ≪≫ kernel.ofMono (F.map (lower K k)))
  · exact (K.isZero_of_isStrictlyGE k i (by omega)).of_iso (tailIso K k i h)

variable [HasExt.{w} C] [HasDerivedCategory.{max u v} C]

lemma single_test (a k : ℤ) (d : ℕ) (h : k + d = a) (N M : C)
    (hs : Subsingleton (Ext.{w} N M d)) :
    Subsingleton (Q.obj (single a N) ⟶ Q.obj (single k M)) := by
  let F := shiftFunctor (DerivedCategory C) a
  let e : F.obj (Q.obj (single a N)) ≅ Q.obj (single 0 N) :=
    ((singleFunctors C).shiftIso a 0 a (by simp)).app N
  let e' : F.obj (Q.obj (single k M)) ≅ (Q.obj (single 0 M))⟦(d:ℤ)⟧ :=
    (shiftFunctorAdd' (DerivedCategory C) k (d:ℤ) a h).app _ ≪≫
      (shiftFunctor (DerivedCategory C) (d:ℤ)).mapIso
        (((singleFunctors C).shiftIso k 0 k (by simp)).app M)
  have hzero : Subsingleton (Q.obj (single 0 N) ⟶ (Q.obj (single 0 M))⟦(d:ℤ)⟧) :=
    (Ext.homEquiv (X:=N) (Y:=M) (n:=d)).symm.subsingleton
  constructor
  intro x y
  apply F.map_injective
  exact (Iso.homCongr e e').injective (hzero.elim _ _)

omit [HasExt.{w} C] in
theorem derived_aux (N : C) (a : ℤ) (t : ℕ) (ht : a < k + t)
    (h : ∀ i : ℤ, k ≤ i → i ≤ a →
      Subsingleton (Q.obj (single a N) ⟶ Q.obj (single i (K.X i)))) :
    Subsingleton (Q.obj (single a N) ⟶ Q.obj K) := by
  induction t generalizing K k with
  | zero =>
    exact subsingleton_hom_of_isStrictlyLE_of_isStrictlyGE (single a N) K a k (by omega)
  | succ t ih =>
    by_cases hka : a < k
    · exact subsingleton_hom_of_isStrictlyLE_of_isStrictlyGE (single a N) K a k hka
    have h₃ := h k le_rfl (le_of_not_gt hka)
    have h₁ : Subsingleton (Q.obj (single a N) ⟶ Q.obj (tail K k)) := by
      apply ih (tail K k) (k + 1) (by omega)
      intro i hi hi'
      let e := (singleFunctor C i).mapIso (tailIso K k i (by omega))
      have : Subsingleton (Q.obj (single a N) ⟶ (singleFunctor C i).obj (K.X i)) := h i (by omega) hi'
      exact (Iso.homCongr (Iso.refl (Q.obj (single a N))) e).subsingleton
    let T := triangleOfSES (lower_exact K k)
    have hz (f : Q.obj (single a N) ⟶ Q.obj K) : f = 0 := by
      obtain ⟨g,hg⟩ := Triangle.coyoneda_exact₂ T
        (triangleOfSES_distinguished (lower_exact K k)) f (h₃.elim _ _)
      rw [hg, h₁.elim g 0, zero_comp]
    exact ⟨fun f g => (hz f).trans (hz g).symm⟩

/-- Termwise vanishing on a diagonal of the hyper-Ext spectral sequence
implies vanishing of the corresponding derived Hom group. -/
theorem derived (N : C) (a : ℤ)
    (h : ∀ (i : ℤ) (d : ℕ), k ≤ i → i + d = a → Subsingleton (Ext.{w} N (K.X i) d)) :
    Subsingleton (Q.obj (single a N) ⟶ Q.obj K) := by
  apply derived_aux K k N a ((a-k).toNat+1) (by omega)
  intro i hi hi'
  exact single_test a i (a-i).toNat (by omega) N _ (h _ _ hi (by omega))

end IsoComm.V19.Hyper

