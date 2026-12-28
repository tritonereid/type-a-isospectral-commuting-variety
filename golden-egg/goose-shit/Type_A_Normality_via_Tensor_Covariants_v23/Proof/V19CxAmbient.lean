import Proof.V19CxReady

/-!
# From a Čech cocycle in chart modules to ambient cochains

The signed differential is compatible with the common rational
ambient module. A local primitive can be cleared by a single
denominator since each degree has only finitely many cells.
-/

noncomputable section

namespace IsoComm.V19.Compress
open Cx

variable {t : ℕ} {K M : Type} [Field K] [AddCommGroup M] [Module K M]

open Cech

variable {R : Type} [CommRing R] [Module R M] {a : ℕ} (X : Cover R M t)

def row (x : X.cube.Term a) : Rows t M :=
  fun S => if h : S.card = a then (x ⟨S,h⟩ : X.part S).val else 0

lemma row_apply (x : X.cube.Term a) {S : Finset (Fin t)} (h : S.card = a) :
    row X x S = (x ⟨S,h⟩ : X.part S).val := dite_eq_left h

lemma row_mem (x : X.cube.Term a) (S : Finset (Fin t)) : row X x S ∈ X.sec S := by
  unfold row
  split
  · rename_i h
    exact Cover.value_mem (X := X) a x ⟨S,h⟩
  · exact (X.sec S).zero_mem

lemma row_zero : row X (0 : X.cube.Term a) = 0 := by
  funext S
  unfold row
  split <;> rfl

lemma row_smul (r : R) (x : X.cube.Term a) : row X (r • x) = r • row X x := by
  funext S
  rw [Pi.smul_apply]
  unfold row
  split
  · rfl
  · rw [smul_zero]

lemma row_ext {x y : X.cube.Term a}
    (h : ∀ S : Finset (Fin t), S.card = a → row X x S = row X y S) : x = y := by
  funext S
  apply Subtype.ext
  have e := h S.val S.property
  rw [row_apply X x S.property,row_apply X y S.property] at e
  exact e

def localSec (P : Ideal R) [P.IsPrime] (S : Finset (Fin t)) : AddSubgroup M where
  carrier := {z | ∃ b ∈ P.primeCompl, b • z ∈ X.sec S}
  zero_mem' := ⟨1,P.primeCompl.one_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨b,hb,hx⟩ ⟨c,hc,hy⟩
    refine ⟨b*c,P.primeCompl.mul_mem hb hc,?_⟩
    rw [smul_add,mul_smul,mul_smul,smul_comm b c x]
    exact (X.sec S).add_mem ((X.sec S).smul_mem _ hx) ((X.sec S).smul_mem _ hy)
  neg_mem' := by
    rintro x ⟨b,hb,hx⟩
    exact ⟨b,hb,by rw [smul_neg]; exact (X.sec S).neg_mem hx⟩

lemma mem_localSec {P : Ideal R} [P.IsPrime] {S : Finset (Fin t)} {x : M} :
    x ∈ localSec X P S ↔ ∃ b ∈ P.primeCompl, b • x ∈ X.sec S := Iff.rfl

lemma of_sec {P : Ideal R} [P.IsPrime] {S : Finset (Fin t)} {x : M}
    (h : x ∈ X.sec S) : x ∈ localSec X P S :=
  ⟨1,P.primeCompl.one_mem,by rw [one_smul]; exact h⟩

lemma clear (P : Ideal R) [P.IsPrime] (ha : 0 < a) (G : Rows t M)
    (h : ∀ S : Finset (Fin t), S.card = a → G S ∈ localSec X P S) :
    ∃ b ∈ P.primeCompl, ∃ y : X.cube.Term a,
      ∀ S : Finset (Fin t), S.card = a → row X y S = b • G S := by
  have he (E : Cell t a) : ∃ b ∈ P.primeCompl, b • G E.val ∈ X.sec E.val :=
    h E.val E.property
  choose b hb hmem using he
  let d := ∏ E, b E
  have hd : d ∈ P.primeCompl := P.primeCompl.prod_mem fun E _ => hb E
  have hpart (E : Cell t a) : d • G E.val ∈ X.part E.val := by
    rw [X.part_eq (Finset.card_pos.mp (E.property.symm ▸ ha))]
    obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ E)
    rw [show d = _ from hc,mul_comm,mul_smul]
    exact (X.sec E.val).smul_mem _ (hmem E)
  exact ⟨d,hd,(fun E => ⟨_,hpart E⟩),fun _ hs => row_apply _ _ hs⟩

section Field

variable (K : Type) [Field K] [Algebra R K] [Module K M] [IsScalarTower R K M]

lemma signed (R : Type) [CommRing R] [Algebra R K] [Module R M] [IsScalarTower R K M]
    (S : Finset (Fin t)) (i : Fin t) (x : M) :
    sign R S i • x = sign K S i • x := by
  rw [← IsScalarTower.algebraMap_smul K]
  simp [sign]

lemma row_d_at (x : X.cube.Term a) (E : Cell t (a+1)) :
    (X.cube.d a x E : X.part E.val).val = boundary K (row X x) E.val := by
  rw [Cube.d_apply,boundary_formula,← Finset.sum_coe_sort E.val]
  let F (i : ↥E.val) : X.part E.val :=
    sign R E.val i.val • Submodule.inclusion (X.mono_part (without_subset E i)) (x (without E i))
  change ((∑ i, F i : X.part E.val) : M) = _
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change sign R E.val i.val • (x (without E i) : X.part (without E i).val).val = _
  rw [signed K R]
  exact congrArg (fun z : M => sign K E.val i.val • z) (row_apply X x (without E i).property).symm

theorem row_d (x : X.cube.Term a) : row X (X.cube.d a x) = boundary K (row X x) := by
  funext S
  by_cases h : S.card = a+1
  · rw [row_apply X _ h]
    exact row_d_at X K x ⟨S,h⟩
  · rw [row,dite_eq_right h,boundary_formula]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne : (S.erase j).card ≠ a := by
      have := Finset.card_erase_add_one hj
      omega
    rw [row,dite_eq_right hne,smul_zero]

end Field

end IsoComm.V19.Compress
