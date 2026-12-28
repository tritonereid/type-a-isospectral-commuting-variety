import Proof.V19CxTensorEntries

/-!
# Compatibility of the face presentation with the expanded tensor space

Each input choice contributes exactly its tensor entries and occupies
disjoint matrix positions. The relation below characterizes both the
expanded tensor and its class in the presentation.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

open Cov

def Fits (F : Raw n m) (T : Expanded n D) : Prop :=
  ∀ (e : Choice D) (r s : Word n D.card), entry (outputWord D r) (inputWord e s) F =
    incl n D (tensorEntry n D (T e) r s)

variable {F G : Raw n m} {T U : Expanded n D}

lemma fits_zero (n : ℕ) (D : Finset (Fin m)) :
    Fits (0 : Raw n m) (0 : Expanded n D) := by
  intro e r s
  simp

lemma Fits.add (hf : Fits F T) (hg : Fits G U) : Fits (F+G) (T+U) := by
  intro e r s
  rw [entry_add,hf,hg,Pi.add_apply,map_add,Pi.add_apply,Pi.add_apply,map_add]

lemma Fits.smul (hf : Fits F T) (f : Free n D) : Fits (incl n D f • F) (f • T) := by
  intro e r s
  rw [entry_smul,hf,ev_incl (outputWord_valid D r),Pi.smul_apply,map_smul,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,map_mul]

lemma fits_decorated (e : Choice D) (σ : Orderings D.card) (f : Free n D)
    (H : TestPoly n D.card) : Fits (decorated e σ f H) (fragment e σ f H) := by
  intro e' r s
  rw [decorated,entry_single,tensorEntry_fragment]
  simp only [inputWord_iff,map_mul,ev_incl (outputWord_valid D r),ev_live]
  split <;> simp

lemma fits_exists (D : Finset (Fin m)) (F : Raw n m) : ∃ T : Expanded n D, Fits F T := by
  refine decorated_induction D (P := fun F => ∃ T : Expanded n D, Fits F T)
    (fun e σ f H => ⟨_,fits_decorated e σ f H⟩) ⟨_,fits_zero _ _⟩ ?_ F
  rintro _ _ ⟨T,hT⟩ ⟨U,hU⟩
  exact ⟨_,hT.add hU⟩

lemma pack_eq_iff_entries :
    pack n D F = pack n D G ↔ ∀ (e : Choice D) (r s : Word n D.card),
      entry (outputWord D r) (inputWord e s) F = entry (outputWord D r) (inputWord e s) G := by
  rw [← sub_eq_zero,← map_sub,pack_eq_zero,rel_iff_words]
  have hsub (c t) : entry c t (F-G) = entry c t F - entry c t G := by
    rw [eq_sub_iff_add_eq,← entry_add,sub_add_cancel]
  simp only [hsub,sub_eq_zero]

lemma Fits.eq_iff (hF : Fits F T) (hG : Fits G U) :
    pack n D F = pack n D G ↔ T = U := by
  rw [pack_eq_iff_entries]
  unfold Fits at hF hG
  simp only [hF,hG,(incl_injective n D).eq_iff]
  constructor
  · intro h
    funext e
    apply tensorEntry_injective
    funext r s
    exact h e r s
  · rintro rfl
    exact fun _ _ _ => rfl

lemma fits_single_exists (hg : generated n D.card) (e : Choice D) (T : TensorPart n D) :
    ∃ F : Raw n m, Fits F (Pi.single e T) := by
  refine tensorPart_induction hg
    (P := fun T => ∃ F : Raw n m, Fits F (Pi.single e T))
    (fun σ f H => ⟨_,fits_decorated e σ f H⟩) ?_ T
  rintro A B ⟨F,hF⟩ ⟨G,hG⟩
  rw [Pi.single_add]
  exact ⟨_,hF.add hG⟩

lemma fits_surjective (hg : generated n D.card) (T : Expanded n D) :
    ∃ F : Raw n m, Fits F T := by
  have hs (I : Finset (Choice D)) : ∃ F : Raw n m, Fits F (∑ e ∈ I, Pi.single e (T e)) := by
    induction I using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨_,fits_zero _ _⟩
    | @insert e I he ih =>
      rw [Finset.sum_insert he]
      obtain ⟨F,hF⟩ := fits_single_exists hg e (T e)
      obtain ⟨G,hG⟩ := ih
      exact ⟨_,hF.add hG⟩
  have hsum : (∑ e, Pi.single e (T e)) = T := by
    funext e
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← hsum]
  exact hs _

end IsoComm.V19.Cx
