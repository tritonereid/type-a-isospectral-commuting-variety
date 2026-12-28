import Proof.V19LocalH
import Proof.V19DepthByFlat

/-!
# Depth for all modules supported on a diagonal

The radical condition allows arbitrary infinitesimal thickenings of
the diagonal. The target can be an infinite module of sections on
an affine chart. No proper-intersection hypothesis is needed.
-/

noncomputable section
namespace IsoComm.V19.Hyper
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open RingTheory.Sequence ModuleCat IsSMulRegular

variable {R : Type} [CommRing R]

lemma radical_ext (N M : ModuleCat.{0} R) (rs : List R)
    (hmem : ∀ a ∈ rs, a ∈ (Module.annihilator R N).radical)
    (hreg : IsWeaklyRegular M rs) :
    ∀ j < rs.length, Subsingleton (Ext N M j) := by
  induction rs generalizing M with
  | nil => simp
  | cons a rs ih =>
    obtain ⟨k,hk⟩ := hmem a List.mem_cons_self
    obtain ⟨ha,hrest⟩ := (isWeaklyRegular_cons_iff _ _ _).mp hreg
    rintro (_ | j) hj
    · have : Subsingleton (N →ₗ[R] M) := by
        refine ⟨fun f g => ?_⟩
        ext x
        apply ha.pow k
        change (a^k) • f x = (a^k) • g x
        rw [← map_smul,← map_smul,Module.mem_annihilator.mp hk x,map_zero,map_zero]
      exact (Ext.addEquiv₀.trans ModuleCat.homAddEquiv).subsingleton
    · have : Subsingleton (Ext N (ModuleCat.of R (QuotSMulTop a M)) j) :=
        ih _ (fun b hb => hmem b (List.mem_cons_of_mem _ hb)) hrest j (Nat.lt_of_succ_lt_succ hj)
      let g (b : R) := AddCommGrpCat.ofHom
        ((Ext.mk₀ (M.smulShortComplex b).f).postcomp N (add_zero (j+1)))
      have hg : Mono (g a) :=
        (Ext.covariant_sequence_exact₁' N ha.smulShortComplex_shortExact j (j+1) rfl).mono_g
          ((AddCommGrpCat.isZero_of_iff_subsingleton.mpr this).eq_zero_of_src _)
      have : Mono (g (a^k)) := by
        simp only [g,smulShortComplex_f_eq_smul_id] at hg ⊢
        exact (Ext.postcomp_smul_id_mono_iff (a^k) (j+1)).mpr
          (((Ext.postcomp_smul_id_mono_iff a (j+1)).mp hg).pow k)
      have hz : g (a^k) = 0 := Ext.postcomp_smul_id_eq_zero_of_mem_annihilator hk (j+1)
      exact AddCommGrpCat.subsingleton_of_isZero (IsZero.of_mono_eq_zero _ hz)

lemma radical_depth (N M : ModuleCat.{0} R) (rs : List R)
    (hmem : ∀ a ∈ rs, a ∈ (Module.annihilator R N).radical)
    (hreg : IsWeaklyRegular M rs) :
    (rs.length : ℕ∞) ≤ N.depth M := by
  apply le_sSup
  intro j hj
  exact radical_ext N M rs hmem hreg j (by simpa using hj)

variable (P : Ideal R) [P.IsPrime]
    (N : ModuleCat.{0} (Localization.AtPrime P))

lemma regular_stalk (M : Type) [AddCommGroup M] [Module R M]
    (rs : List R) (hm : ∀ a ∈ rs, algebraMap R (Localization.AtPrime P) a ∈
      (Module.annihilator (Localization.AtPrime P) N).radical)
    (hr : IsWeaklyRegular M rs) : (rs.length : ℕ∞) ≤ N.depth (loc P M) := by
  let S := Localization.AtPrime P
  have h := hr.of_isLocalizedModule S P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl M)
  have h' : ∀ a ∈ rs.map (algebraMap R S), a ∈ (Module.annihilator S N).radical := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hm b hb
  simpa only [List.length_map] using radical_depth N (loc P M) _ h' h

end IsoComm.V19.Hyper
