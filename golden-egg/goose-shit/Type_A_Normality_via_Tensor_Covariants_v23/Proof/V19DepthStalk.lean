import Proof.V19DepthParams
import Proof.V19DepthPi
import Proof.V19CxTotal

/-!
# Stalkwise Ext-depth along the diagonal

The ideal is the ideal of the diagonal itself in each ambient local
ring. Working with this ideal also implies the bound for depth at the
maximal ideal. The estimates apply to the full degree term, allowing
some or all of its faces to vanish at the chosen prime.
-/

noncomputable section
namespace IsoComm.V19.Stratum
open Chart.Row Depth Cx Coloring TensorProduct RingTheory.Sequence
open scoped Classical
variable {n m d : ℕ} {α : Type*} [DecidableEq α] (s : Stratum n m α)
  {D : Finset (Fin m)}

def bound (d : ℕ) : ℕ := s.rank - d + (s.rank - d - s.zfiber)

lemma le_bound : s.rank - d ≤ s.bound d := Nat.le_add_right ..

lemma bound_of_inj (h : Function.Injective s.z) :
    s.bound d = 2 * (s.rank - d) := by
  rw [bound,s.zfiber_zero h,Nat.sub_zero,two_mul]

lemma Frame.length_bound (F : s.Frame D) : F.params.length = s.bound D.card := by
  rw [F.params_length,bound,F.count,← F.count_z]
  omega

lemma transfer_hits {β : Type*} [DecidableEq β] {t : Stratum n m β}
    (h : t.diagonal ≤ s.diagonal) : t.hits ⊆ s.hits := by
  intro k hk
  obtain ⟨i,hi⟩ := (t.mem_hits _).mp hk
  exact (s.mem_hits _).mpr ⟨i,(t.diagonal_le_diagonal s).mp h (.inl i) (.inr k) hi⟩

variable (P : Ideal (TestPoly n m)) [P.IsPrime]

abbrev stalkIdeal : Ideal (Localization.AtPrime P) :=
  s.diagonal.map (algebraMap _ (Localization.AtPrime P))

abbrev alongDepth (M : Type) [AddCommGroup M] [Module (TestPoly n m) M] :=
  stalkDepth P (s.stalkIdeal P) M

omit [DecidableEq α] in
lemma stalkIdeal_le_maximal (he : s.diagonal ≤ P) :
    s.stalkIdeal P ≤ IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P a).mpr (he ha)

theorem face_depth (hs : (PrimeStratum P).diagonal ≤ s.diagonal)
    {I M : Type} [AddCommGroup M] [Module (Y n) M] [Module (Coeff n) M]
    [IsScalarTower (Y n) (Coeff n) M] [Module.Flat (Y n) M]
    (e : Face n D ≃ₗ[Free n D] (I → Free n D ⊗[Coeff n] M))
    {J : Ideal (Localization.AtPrime P)} (hJ : s.stalkIdeal P ≤ J) :
    (s.bound D.card : ℕ∞) ≤ stalkDepth P J (Face n D) := by
  cases subsingleton_or_nontrivial (LocalizedModule.AtPrime P (Face n D)) with
  | inl h =>
    rw [stalkDepth,Ideal.depth_eq_top_of_subsingleton]
    exact le_top
  | inr h =>
    obtain ⟨F⟩ := s.frame_exists D ((subset_hits P D).trans (s.transfer_hits hs))
    have hreg : IsWeaklyRegular (Face n D) F.params :=
      (e.isWeaklyRegular_congr F.params).mpr (regular_pi I (F.params_regular M))
    have ht : IsWeaklyRegular (Face n D) (F.params.map (incl n D)) :=
      regular_transport (AddEquiv.refl (Face n D)) (incl n D) (fun a x => by exact free_smul a x) hreg
    have hm : ∀ a ∈ F.params.map (incl n D),
        algebraMap (TestPoly n m) (Localization.AtPrime P) a ∈ J :=
      fun a ha => hJ (Ideal.mem_map_of_mem _ (F.params_diagonal a ha))
    have hb := stalkDepth_of_regular P _ _ hm ht
    rwa [List.length_map,Frame.length_bound] at hb

theorem term_depth (hs : (PrimeStratum P).diagonal ≤ s.diagonal)
    {I M : Cell m d → Type} [∀ E, AddCommGroup (M E)] [∀ E, Module (Y n) (M E)]
    [∀ E, Module (Coeff n) (M E)] [∀ E, IsScalarTower (Y n) (Coeff n) (M E)]
    [∀ E, Module.Flat (Y n) (M E)]
    (e : ∀ E : Cell m d,
      Face n E.val ≃ₗ[Free n E.val] (I E → Free n E.val ⊗[Coeff n] M E))
    {J : Ideal (Localization.AtPrime P)} (hJ : s.stalkIdeal P ≤ J) :
    (s.bound d : ℕ∞) ≤ stalkDepth P J (term n m d) := by
  apply pi_depth P J (fun E : Cell m d => Face n E.val)
  intro E
  have h := s.face_depth P hs (e E) hJ
  rwa [E.property] at h

end IsoComm.V19.Stratum
