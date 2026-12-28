import Proof.V19CxVanish

/-!
# A criterion on rational sections for localized Čech exactness
-/

noncomputable section

namespace IsoComm.V19.Compress
open Cx

variable {t : ℕ} {K M : Type} [Field K] [AddCommGroup M] [Module K M]

open Cech

variable {R : Type} [CommRing R] [Module R M] (X : Cover R M t)
  (P : Ideal R) [P.IsPrime] {a : ℕ}

def Valid (a : ℕ) (F : Rows t M) : Prop :=
  (∀ S, F S ∈ X.sec S) ∧ (∀ S : Finset (Fin t), S.card ≠ a → F S = 0)

lemma valid_row (x : X.cube.Term a) : Valid X a (row X x) :=
  ⟨row_mem X x,fun S h => by rw [row,dite_eq_right h]⟩

lemma realize (ha : 0 < a) {F : Rows t M} (hf : Valid X a F) :
    ∃ x : X.cube.Term a, row X x = F := by
  have hm (E : Cell t a) : F E.val ∈ X.part E.val := by
    rw [X.part_eq (Finset.card_pos.mp (E.property.symm ▸ ha))]
    exact hf.1 _
  refine ⟨fun E => ⟨_,hm E⟩,?_⟩
  funext S
  by_cases h : S.card = a
  · exact row_apply X _ h
  unfold row
  rw [dite_eq_right h,hf.2 _ h]

lemma exists_boundary (h : Subsingleton (X.H P.primeCompl a)) (x : X.cube.Term (a+1))
    (hx : X.cube.d (a+1) x = 0) :
    ∃ b ∈ P.primeCompl, ∃ y : X.cube.Term a, X.cube.d a y = b • x := by
  have hz : X.cube.delta P.primeCompl (a+1) (LocalizedModule.mk x 1) = 0 := by
    rw [LocalizedModule.map_mk,hx,LocalizedModule.zero_mk]
  obtain ⟨z,hz⟩ := ((X.cube.exact_iff P.primeCompl a).mpr h _).mp hz
  induction z using LocalizedModule.induction_on with
  | _ y s =>
    rw [LocalizedModule.map_mk] at hz
    obtain ⟨u,hu⟩ := LocalizedModule.mk_eq.mp hz
    rw [one_smul,← mul_smul,Submonoid.smul_def,← map_smul] at hu
    exact ⟨(u*s).val,(u*s).property,u • y,hu⟩

variable (K : Type) [Field K] [Algebra R K] [Module K M] [IsScalarTower R K M]

def Solves (a : ℕ) : Prop :=
  ∀ F : Rows t M, Valid X (a+1) F → boundary K F = 0 →
    ∃ b ∈ P.primeCompl, ∃ G : Rows t M, Valid X a G ∧ boundary K G = b • F

lemma solves_iff (ha : 0 < a) : Solves X P K a ↔ Subsingleton (X.H P.primeCompl a) := by
  constructor
  · intro h
    apply (X.cube.exact_iff P.primeCompl a).mp
    apply local_exact X P
    intro x hx
    have hc : boundary K (row X x) = 0 := by rw [← row_d X K,hx,row_zero]
    obtain ⟨b,hb,G,hG,hG'⟩ := h _ (valid_row X x) hc
    obtain ⟨y,hy⟩ := realize X ha hG
    refine ⟨b,hb,y,row_ext X fun S _ => ?_⟩
    rw [row_smul,row_d X K,hy,hG']
  · intro h F hF hc
    obtain ⟨x,rfl⟩ := realize X (Nat.succ_pos _) hF
    have hx : X.cube.d (a+1) x = 0 := by
      apply row_ext X
      intro S _
      rw [row_d X K,hc,row_zero]
    obtain ⟨b,hb,y,hy⟩ := exists_boundary X P h x hx
    refine ⟨b,hb,row X y,valid_row X y,?_⟩
    rw [← row_d X K,hy,row_smul]

lemma d_closed {F : Rows t M} (ha : 0 < a) (hF : Valid X a F) :
    Valid X (a+1) (boundary K F) ∧ boundary K (boundary K F) = 0 := by
  obtain ⟨x,rfl⟩ := realize X ha hF
  rw [← row_d X K,← row_d X K,Cube.d_d,row_zero]
  exact ⟨valid_row X _,rfl⟩

lemma boundary_smul (r : R) (F : Rows t M) :
    boundary K (r • F) = r • boundary K F := by
  rw [← IsScalarTower.algebraMap_smul K,map_smul,IsScalarTower.algebraMap_smul]


end IsoComm.V19.Compress
