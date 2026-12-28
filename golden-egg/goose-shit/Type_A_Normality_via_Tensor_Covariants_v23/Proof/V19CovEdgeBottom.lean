import Proof.V19LocalH

/-!
# Bottom terms and the two edge maps of a supported Hom group

The bottom projection is natural under endomorphisms. When the
two adjacent Hom groups to that projection vanish, every map to
the full target lifts uniquely to the tail.
-/

noncomputable section
namespace IsoComm.V19.Edge
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Pretriangulated
open DerivedCategory Hyper
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : CochainComplex C ℤ) (b : ℤ) [K.IsStrictlyGE b]

lemma lower_comm (φ : K ⟶ K) : φ ≫ lower K b =
    lower K b ≫ (HomologicalComplex.single C (.up ℤ) b).map (φ.f b) := by
  apply HomologicalComplex.to_single_hom_ext
  simp [lower,HomologicalComplex.mkHomToSingle_f,HomologicalComplex.single_map_f_self]

def tailMap (φ : K ⟶ K) : tail K b ⟶ tail K b :=
  kernel.lift _ (kernel.ι _ ≫ φ) (by
    rw [Category.assoc,lower_comm,← Category.assoc,kernel.condition,zero_comp])

lemma tailMap_comm (φ : K ⟶ K) :
    tailMap K b φ ≫ kernel.ι (lower K b) = kernel.ι (lower K b) ≫ φ := kernel.lift_ι _ _ _

lemma tailIso_hom (i : ℤ) (hi : i ≠ b) :
    (tailIso K b i hi).hom = (kernel.ι (lower K b)).f i := by
  rw [tailIso,Iso.trans_hom,PreservesKernel.iso_hom,asIso_hom,kernelComparison_comp_ι]
  rfl

lemma tail_naturality (φ : K ⟶ K) (i : ℤ) (hi : i ≠ b) :
    (tailMap K b φ).f i ≫ (tailIso K b i hi).hom = (tailIso K b i hi).hom ≫ φ.f i := by
  rw [tailIso_hom]
  exact congrArg (fun f => HomologicalComplex.Hom.f f i) (tailMap_comm K b φ)

variable [HasDerivedCategory.{max u v} C]
variable (N : C) (a : ℤ)

lemma lower_comm_Q (φ : K ⟶ K) : Q.map φ ≫ Q.map (lower K b) =
    Q.map (lower K b) ≫ (singleFunctor C b).map (φ.f b) := by
  rw [← Q.map_comp,lower_comm,Q.map_comp]
  rfl

lemma lift (f : (singleFunctor C a).obj N ⟶ Q.obj K) (h : f ≫ Q.map (lower K b) = 0) :
    ∃ g : (singleFunctor C a).obj N ⟶ Q.obj (tail K b),
      f = g ≫ Q.map (kernel.ι (lower K b)) :=
  Triangle.coyoneda_exact₂ (triangleOfSES (lower_exact K b))
    (triangleOfSES_distinguished (lower_exact K b)) f h

lemma tail_inj (h : Subsingleton
    ((singleFunctor C (a-1)).obj N ⟶ (singleFunctor C b).obj (K.X b)))
    (g : (singleFunctor C a).obj N ⟶ Q.obj (tail K b))
    (hg : g ≫ Q.map (kernel.ι (lower K b)) = 0) : g = 0 := by
  let T := triangleOfSES (lower_exact K b)
  let F := shiftFunctor (DerivedCategory C) (1 : ℤ)
  let e : F.obj ((singleFunctor C a).obj N) ≅ (singleFunctor C (a-1)).obj N :=
    ((singleFunctors C).shiftIso 1 (a-1) a (by omega)).app N
  have hzero : Subsingleton (F.obj ((singleFunctor C a).obj N) ⟶ T.obj₃) :=
    (Iso.homCongr e (Iso.refl ((singleFunctor C b).obj (K.X b)))).subsingleton
  have he : F.map g ≫ F.map T.mor₁ = 0 := by
    rw [← F.map_comp]
    change F.map (g ≫ Q.map (kernel.ι (lower K b))) = 0
    rw [hg,F.map_zero]
  obtain ⟨u,hu⟩ := Triangle.coyoneda_exact₁ T
    (triangleOfSES_distinguished (lower_exact K b)) (F.map g) he
  apply F.map_injective
  rw [F.map_zero,hu,hzero.elim u 0,zero_comp]

end IsoComm.V19.Edge
