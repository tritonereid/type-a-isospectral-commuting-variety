import Proof.V19DepthStratumFrame
import Proof.V19DepthShift
import Proof.V19DepthY
import Proof.V19DepthDiagonal
import Proof.V19CxBase
import Mathlib.Data.Finset.Sum

/-!
# The regular sequence on each supported face

The base variables are the second coordinates bᵢ. First change these to
independent differences of b-coordinates. Then extend by the free p-slots
and, over the full eigenvalue ring, subtract the anchor variables in each
of their two coordinates. Every member of the sequence vanishes along
the stratum.
-/

noncomputable section
namespace IsoComm.V19.Stratum.Frame
open MvPolynomial RingTheory.Sequence Chart.Row Depth Cx Coloring TensorProduct
variable {n m : ℕ} {α : Type*} [DecidableEq α] {s : Stratum n m α} {D : Finset (Fin m)}
  (F : s.Frame D)

abbrev Slot (D : Finset (Fin m)) := ↥Dᶜ ⊕ ↥Dᶜ
abbrev Index (n : ℕ) (D : Finset (Fin m)) := Slot D ⊕ Fin n

def Pvars : Finset (Slot D) := F.V.disjSum F.V
def Zvars : Finset (Index n D) := (∅ : Finset (Slot D)).disjSum F.U
def vars : Finset (Index n D) := F.Pvars.disjSum F.U

def Zpivot : Index n D → MvPolynomial (Index n D) ℂ
  | .inl _ => 0
  | .inr i => X (.inr (F.rz i))

def Ppivot : Slot D → Free n D
  | .inl k => match F.rp k with
    | .inl i => C (X (.inl i))
    | .inr l => X (.inl l)
  | .inr k => match F.rp k with
    | .inl i => C (X (.inr i))
    | .inr l => X (.inr l)

lemma Zfixed : ∀ i ∈ F.Zvars, flip F.Zvars F.Zpivot (F.Zpivot i) = F.Zpivot i := by
  rintro (j|i) hi
  · simp [Zvars] at hi
  have hr := (F.rz_valid i (by simpa [Zvars] using hi)).1
  simp [Zpivot,Zvars,hr]

lemma Pfixed : ∀ j ∈ F.Pvars, flip F.Pvars F.Ppivot (F.Ppivot j) = F.Ppivot j := by
  rintro (k|k) hk
  all_goals
    have hr := F.rp_valid k (by simpa [Pvars] using hk)
    cases hh : F.rp k with
    | inl i => simp [Ppivot,hh]
    | inr l =>
      rw [hh] at hr
      have hl : l ∉ F.V := hr.1
      simp [Ppivot,hh,Pvars,hl]

def Zchange : MvPolynomial (Index n D) ℂ ≃ₐ[ℂ] MvPolynomial (Slot D) (Y n) :=
  (flipEquiv F.Zvars F.Zpivot F.Zfixed).trans (sumAlgEquiv ℂ (Slot D) (Fin n))

def Pchange : Free n D ≃ₐ[Coeff n] Free n D := flipEquiv F.Pvars F.Ppivot F.Pfixed

def parameter (j : Index n D) : Free n D :=
  F.Pchange (MvPolynomial.map (algebraMap (Y n) (Coeff n)) (F.Zchange (X j)))

def params : List (Free n D) := F.vars.toList.map F.parameter

lemma params_length : F.params.length = F.U.card + 2 * F.V.card := by
  simp only [params,List.length_map,Finset.length_toList,vars,Pvars,Finset.card_disjSum]
  omega

theorem params_regular (M : Type*) [AddCommGroup M] [Module (Y n) M] [Module (Coeff n) M]
    [IsScalarTower (Y n) (Coeff n) M] [Module.Flat (Y n) M] :
    IsWeaklyRegular (Free n D ⊗[Coeff n] M) F.params := by
  have hz := regular_equiv F.Zchange.toRingEquiv
    (regular_vars F.vars.toList (Finset.nodup_toList _))
  have h := regular_extension M F.Pchange hz
  rw [List.map_map,List.map_map] at h
  exact h

lemma param_z (i : Fin n) (hi : i ∈ F.U) :
    F.parameter (.inr i) =
      C (X (.inr (F.rz i))) - C (X (.inr i)) := by
  have he : algebraMap (Y n) (Coeff n) = (bCoeff n).toRingHom := rfl
  simp [parameter,Zchange,Pchange,Zvars,Zpivot,hi,he]

lemma param_p (j : Slot D) (hj : j ∈ F.Pvars) :
    F.parameter (.inl j) = F.Ppivot j - X j := by
  simp [parameter,Zchange,Pchange,Zvars,hj]

theorem params_diagonal :
    ∀ a ∈ F.params.map (incl n D), a ∈ s.diagonal := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  rw [Finset.mem_toList] at hj
  cases j with
  | inr i =>
    have hi : i ∈ F.U := Finset.inr_mem_disjSum.mp hj
    rw [param_z F i hi,map_sub,incl_C,incl_C,rename_X,rename_X]
    exact (s.diff_Y (.inl (F.rz i)) (.inl i)).mpr (F.rz_valid i hi).2
  | inl v =>
    have hv : v ∈ F.Pvars := Finset.inl_mem_disjSum.mp hj
    rw [param_p F v hv,map_sub,incl_X]
    cases v with
    | inl k =>
      have hr := F.rp_valid k (Finset.inl_mem_disjSum.mp hv)
      cases he : F.rp k with
      | inl i =>
        rw [he] at hr
        simp only [Ppivot,he,incl_C,rename_X]
        exact (s.diff_X (.inl i) (.inr k)).mpr hr
      | inr l =>
        rw [he] at hr
        simp only [Ppivot,he,incl_X]
        exact (s.diff_X (.inr l) (.inr k)).mpr hr.2
    | inr k =>
      have hr := F.rp_valid k (Finset.inr_mem_disjSum.mp hv)
      cases he : F.rp k with
      | inl i =>
        rw [he] at hr
        simp only [Ppivot,he,incl_C,rename_X]
        exact (s.diff_Y (.inl i) (.inr k)).mpr hr
      | inr l =>
        rw [he] at hr
        simp only [Ppivot,he,incl_X]
        exact (s.diff_Y (.inr l) (.inr k)).mpr hr.2

open scoped Classical in
theorem params_mem (P : Ideal (TestPoly n m)) (F : (PrimeStratum P).Frame D) :
    ∀ a ∈ F.params.map (incl n D), a ∈ P :=
  fun a ha => prime_diagonal_le P (F.params_diagonal a ha)

end IsoComm.V19.Stratum.Frame
