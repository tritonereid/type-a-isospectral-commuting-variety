import Proof.RowBound

/-!
# Depth bounds on sums of localized modules

A finite decomposition of the identity passes to Ext. Writing it by
projections and sections also handles the empty family of faces.
-/

noncomputable section
namespace IsoComm.V19.Depth
open CategoryTheory CategoryTheory.Abelian Acyclic
universe u
variable {R : Type u} [CommRing R]
variable {ι : Type u} [Fintype ι] {M : Type u} [AddCommGroup M] [Module R M]
  {N : ι → Type u} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

lemma sum_depth (I : Ideal R) (f : ∀ i, M →ₗ[R] N i) (g : ∀ i, N i →ₗ[R] M)
    (he : ∑ i, (g i).comp (f i) = LinearMap.id)
    {d : ℕ∞} (h : ∀ i, d ≤ I.depth (ModuleCat.of R (N i))) :
    d ≤ I.depth (ModuleCat.of R M) := by
  let X := ModuleCat.of R (Shrink.{u} (R ⧸ I))
  have hfg : ∑ i, ModuleCat.ofHom (f i) ≫ ModuleCat.ofHom (g i) = 𝟙 _ := by
    simp only [← ModuleCat.ofHom_comp]
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_sum]
    exact he
  unfold Ideal.depth ModuleCat.depth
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

lemma localize_comp (S : Submonoid R) {T : Type u} [AddCommGroup T] [Module R T]
    (f : M →ₗ[R] T) (g : T →ₗ[R] M) :
    (LocalizedModule.map S g).comp (LocalizedModule.map S f) =
      LocalizedModule.map S (g.comp f) := by
  apply LinearMap.ext
  intro x
  induction x using LocalizedModule.induction_on with
  | _ x s => simp

abbrev stalkDepth (P : Ideal R) [P.IsPrime] (J : Ideal (Localization.AtPrime P))
    (M : Type u) [AddCommGroup M] [Module R M] : ℕ∞ :=
  J.depth (ModuleCat.of (Localization.AtPrime P) (LocalizedModule.AtPrime P M))

theorem pi_depth (P : Ideal R) [P.IsPrime] (J : Ideal (Localization.AtPrime P)) (N : ι → Type u)
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    {d : ℕ∞} (h : ∀ i, d ≤ stalkDepth P J (N i)) :
    d ≤ stalkDepth P J (∀ i, N i) := by
  classical
  let f (i) : (∀ i, N i) →ₗ[R] N i := LinearMap.proj i
  let g (i) : N i →ₗ[R] (∀ i, N i) := LinearMap.single R N i
  have hsum : ∑ i, (g i).comp (f i) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    exact Finset.univ_sum_single x
  refine sum_depth _ (fun i => LocalizedModule.map P.primeCompl (f i))
    (fun i => LocalizedModule.map P.primeCompl (g i)) ?_ h
  simp only [localize_comp,← map_sum,hsum,LocalizedModule.map_id]

theorem stalkDepth_of_regular (P : Ideal R) [P.IsPrime] (J : Ideal (Localization.AtPrime P))
    (rs : List R) (hm : ∀ a ∈ rs, algebraMap R (Localization.AtPrime P) a ∈ J)
    (hr : RingTheory.Sequence.IsWeaklyRegular M rs) : (rs.length : ℕ∞) ≤ stalkDepth P J M := by
  let S := Localization.AtPrime P
  have h := hr.of_isLocalizedModule S P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl M)
  have h' : ∀ a ∈ rs.map (algebraMap R S), a ∈ J := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hm b hb
  simpa only [List.length_map] using depth_of_regular J
    (ModuleCat.of S (LocalizedModule.AtPrime P M)) _ h' h

end IsoComm.V19.Depth
