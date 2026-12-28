import Proof.V19CxAugment
import Proof.V19CxSectionExact
import Proof.V19CxCycleLift

/-! Lifting global sections from local lifts and Čech exactness. -/

noncomputable section

namespace IsoComm.V19.Cech.Direct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

variable {X : Scheme.{0}} {t d : ℕ}

open Cx

variable {R : Type} [CommRing R] {W : X.Opens} (a : R →+* Γ(X, W))
    (U : Fin t → X.Opens) {S : ShortComplex X.Modules}

lemma vertex_lifts (x : Γ(S.X₃, W))
    (hU : ∀ i, U i ≤ W)
    (hl : ∀ i, ∃ y : Γ(S.X₂, U i), S.g.app _ y = raw S.X₃ (hU i) x) :
    ∃ y : (cube a U S.X₂).Term 1, (toCube a U S.g).degree 1 y =
      (cube a U S.X₃).d 0 (aug a U S.X₃ x) := by
  have e (D : Cell t 1) : ∃ y : (cube a U S.X₂).obj D.val,
      (toCube a U S.g).app D.val y = (cube a U S.X₃).d 0 (aug a U S.X₃ x) D := by
    obtain ⟨i,rfl⟩ := vertex_onto D
    obtain ⟨y,hy⟩ := hl i
    have k : face W U (vertex i).val ≤ U i := (face_vertex U i).le.trans inf_le_right
    refine ⟨raw S.X₂ k y,?_⟩
    erw [d_aug a U (M:=S.X₃) x i]
    exact (raw_hom S.g k y).symm.trans
      ((congrArg (raw S.X₃ k) hy).trans (raw_raw S.X₃ _ _ _))
  choose y hy using e
  exact ⟨y,funext hy⟩

theorem global_lift (h : S.ShortExact)
    (hA : Exact (cube a U S.X₁)) (hB : Flasque S.X₂)
    (hU : ∀ i, U i ≤ W) (hc : W ≤ iSup U)
    (x : Γ(S.X₃, W)) (hl : ∀ i, ∃ y : Γ(S.X₂, U i), S.g.app _ y = raw S.X₃ (hU i) x) :
    ∃ y : Γ(S.X₂, W), S.g.app _ y = x := by
  let := h.mono_f
  obtain ⟨y,hy⟩ := vertex_lifts (S:=S) a U x hU hl
  obtain ⟨z,hz⟩ := primitive _ _ (mono_cell a U S.f) (exact_cell a U h) hA
    (flasque_exact a U hB) _ ((cube a U S.X₃).d_d 0 _) y hy
  obtain ⟨z,rfl⟩ := (aug_bijective a U S.X₂).2 z
  rw [aug_map] at hz
  exact ⟨z,(aug_bijective a U S.X₃).1 (d0_injective a U S.X₃ hc hz)⟩

end IsoComm.V19.Cech.Direct

