import Proof.V19Radical
import Proof.V19CxMaps

/-!
# Depth bounds on sums of localized modules

A finite decomposition of the identity passes to Ext. Writing it by
projections and sections also handles the empty family of faces.
-/

noncomputable section
namespace IsoComm.V19.Hyper
open CategoryTheory CategoryTheory.Abelian Depth
variable {R : Type} [CommRing R]
variable {ι : Type} [Fintype ι] {M : Type} [AddCommGroup M] [Module R M]
  {N : ι → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

lemma split_depth (X : ModuleCat.{0} R) (f : ∀ i, M →ₗ[R] N i) (g : ∀ i, N i →ₗ[R] M)
    (he : ∑ i, (g i).comp (f i) = LinearMap.id)
    {d : ℕ∞} (h : ∀ i, d ≤ X.depth (ModuleCat.of R (N i))) :
    d ≤ X.depth (ModuleCat.of R M) := by
  have hfg : ∑ i, ModuleCat.ofHom (f i) ≫ ModuleCat.ofHom (g i) = 𝟙 _ := by
    simp only [← ModuleCat.ofHom_comp]
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_sum]
    exact he
  unfold ModuleCat.depth
  apply le_sSup
  intro j hj
  have hzero (i) : Subsingleton (Ext X (ModuleCat.of R (N i)) j) :=
    ModuleCat.subsingleton_ext_of_lt_depth (lt_of_lt_of_le hj (h i))
  have hsplit (a : Ext X (ModuleCat.of R M) j) :
      (∑ i, (a.comp (Ext.mk₀ (ModuleCat.ofHom (f i))) (add_zero j)).comp
        (Ext.mk₀ (ModuleCat.ofHom (g i))) (add_zero j)) = a := by
    simp only [Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀,← Ext.comp_sum,← Ext.mk₀_sum,
      hfg,Ext.comp_mk₀_id]
  constructor
  intro a b
  rw [← hsplit a,← hsplit b]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact Subsingleton.elim _ _

theorem depth_pi (P : Ideal R) [P.IsPrime] (J : ModuleCat.{0} (Localization.AtPrime P)) (N : ι → Type)
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    {d : ℕ∞} (h : ∀ i, d ≤ J.depth (loc P (N i))) :
    d ≤ J.depth (loc P (∀ i, N i)) := by
  classical
  let f (i) : (∀ i, N i) →ₗ[R] N i := LinearMap.proj i
  let g (i) : N i →ₗ[R] (∀ i, N i) := LinearMap.single R N i
  have hsum : ∑ i, (g i).comp (f i) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    exact Finset.univ_sum_single x
  refine split_depth J (fun i => LocalizedModule.map P.primeCompl (f i))
    (fun i => LocalizedModule.map P.primeCompl (g i)) ?_ h
  simp only [localize_comp,← map_sum,hsum,LocalizedModule.map_id]

end IsoComm.V19.Hyper

namespace IsoComm.V19.Stratum
open Chart.Row Depth Cx Coloring TensorProduct RingTheory.Sequence Hyper
open scoped Classical
variable {n m d : ℕ} {α : Type*} [DecidableEq α] (s : Stratum n m α)
  {D : Finset (Fin m)} (P : Ideal (TestPoly n m)) [P.IsPrime]
  (N : ModuleCat.{0} (Localization.AtPrime P))

theorem face_test (hs : (PrimeStratum P).diagonal ≤ s.diagonal)
    {I M : Type} [AddCommGroup M] [Module (Y n) M] [Module (Coeff n) M]
    [IsScalarTower (Y n) (Coeff n) M] [Module.Flat (Y n) M]
    (e : Face n D ≃ₗ[Free n D] (I → Free n D ⊗[Coeff n] M))
    (hJ : s.stalkIdeal P ≤ (Module.annihilator (Localization.AtPrime P) N).radical) :
    (s.bound D.card : ℕ∞) ≤ N.depth (loc P (Face n D)) := by
  cases subsingleton_or_nontrivial (LocalizedModule.AtPrime P (Face n D)) with
  | inl h =>
    have : Subsingleton (loc P (Face n D)) := h
    rw [ModuleCat.depth_eq_top_of_subsingleton]
    exact le_top
  | inr h =>
    obtain ⟨F⟩ := s.frame_exists D ((subset_hits P D).trans (s.transfer_hits hs))
    have hreg : IsWeaklyRegular (Face n D) F.params :=
      (e.isWeaklyRegular_congr F.params).mpr (regular_pi I (F.params_regular M))
    have ht : IsWeaklyRegular (Face n D) (F.params.map (incl n D)) :=
      regular_transport (AddEquiv.refl (Face n D)) (incl n D) (fun a x => by exact free_smul a x) hreg
    have hm : ∀ a ∈ F.params.map (incl n D),
        algebraMap (TestPoly n m) (Localization.AtPrime P) a ∈ (Module.annihilator (Localization.AtPrime P) N).radical :=
      fun a ha => hJ (Ideal.mem_map_of_mem _ (F.params_diagonal a ha))
    have hb := regular_stalk P N _ _ hm ht
    rwa [List.length_map,Frame.length_bound] at hb

theorem term_test (hs : (PrimeStratum P).diagonal ≤ s.diagonal)
    {I M : Cell m d → Type} [∀ E, AddCommGroup (M E)] [∀ E, Module (Y n) (M E)]
    [∀ E, Module (Coeff n) (M E)] [∀ E, IsScalarTower (Y n) (Coeff n) (M E)]
    [∀ E, Module.Flat (Y n) (M E)]
    (e : ∀ E : Cell m d,
      Face n E.val ≃ₗ[Free n E.val] (I E → Free n E.val ⊗[Coeff n] M E))
    (hJ : s.stalkIdeal P ≤ (Module.annihilator (Localization.AtPrime P) N).radical) :
    (s.bound d : ℕ∞) ≤ N.depth (loc P (term n m d)) := by
  apply depth_pi P N (fun E : Cell m d => Face n E.val)
  intro E
  have h := s.face_test P N hs (e E) hJ
  rwa [E.property] at h

end IsoComm.V19.Stratum

