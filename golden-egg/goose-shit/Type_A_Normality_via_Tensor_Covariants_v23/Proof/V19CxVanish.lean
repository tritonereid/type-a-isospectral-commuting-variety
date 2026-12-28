import Proof.V19CxAmbient

/-!
# A criterion for vanishing above a smaller number of affine coordinates
-/

noncomputable section

namespace IsoComm.V19.Compress
open Cx

variable {t : ℕ} {K M : Type} [Field K] [AddCommGroup M] [Module K M]

open Cech

variable {R : Type} [CommRing R] [Module R M] (X : Cover R M t)
  (P : Ideal R) [P.IsPrime] {a r : ℕ}

lemma local_exact (a : ℕ)
    (lift : ∀ x : X.cube.Term (a+1), X.cube.d (a+1) x = 0 →
      ∃ b ∈ P.primeCompl, ∃ y : X.cube.Term a, X.cube.d a y = b • x) :
    Function.Exact (X.cube.delta P.primeCompl a) (X.cube.delta P.primeCompl (a+1)) := by
  intro z
  constructor
  · induction z using LocalizedModule.induction_on with
    | _ x s =>
      rw [LocalizedModule.map_mk]
      intro hz
      have he : LocalizedModule.mk (X.cube.d (a+1) x) s =
          LocalizedModule.mk (0 : X.cube.Term (a+1+1)) (1 : P.primeCompl) :=
        hz.trans (LocalizedModule.zero_mk _).symm
      obtain ⟨u,hu⟩ := LocalizedModule.mk_eq.mp he
      rw [one_smul,smul_zero,smul_zero,Submonoid.smul_def,← map_smul] at hu
      obtain ⟨b,hb,y,hy⟩ := lift _ hu
      let v : P.primeCompl := ⟨b,hb⟩
      refine ⟨LocalizedModule.mk y (v * (u*s)),?_⟩
      rw [LocalizedModule.map_mk,hy]
      change LocalizedModule.mk (v • u • x) (v * (u*s)) = _
      rw [LocalizedModule.mk_cancel_common_left,LocalizedModule.mk_cancel_common_left]
  · rintro ⟨y,rfl⟩
    exact Cube.delta_delta _ _ _ y

variable (K : Type) [Field K] [CharZero K] [Algebra R K]
  [Module K M] [IsScalarTower R K M]

def Compressible (r : ℕ) : Prop :=
  ∀ F : Rows t M, (∀ S, F S ∈ X.sec S) →
    ∃ W : Weights t K, (∀ i, ∑ j, W i j = 1) ∧ RankBound W r ∧
      ∀ S, S.Nonempty → hom W F S ∈ localSec X P S

theorem vanishing (h : Compressible X P K r) (ha : 0 < a) (hr : r ≤ a) :
    Subsingleton (X.H P.primeCompl a) := by
  apply (X.cube.exact_iff P.primeCompl a).mp
  apply local_exact X P
  intro x hx
  obtain ⟨W,hw,hb,hh⟩ := h (row X x) (row_mem X x)
  obtain ⟨b,hb',y,hy⟩ := clear X P ha (hom W (row X x))
    (fun S hs => hh S (Finset.card_pos.mp (hs.symm ▸ ha)))
  have hz : boundary K (row X x) = 0 := by rw [← row_d X K,hx,row_zero]
  refine ⟨b,hb',y,?_⟩
  apply row_ext
  intro S hS
  have hlt : r < S.card := by omega
  rw [row_d X K,row_smul,Pi.smul_apply,← primitive W hw hb _ hz S hlt,
    boundary_formula,boundary_formula,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hy _ (by rw [Finset.card_erase_of_mem hj,hS,Nat.add_sub_cancel]),
    ← IsScalarTower.algebraMap_smul K b,← IsScalarTower.algebraMap_smul K b,smul_comm]

end IsoComm.V19.Compress
