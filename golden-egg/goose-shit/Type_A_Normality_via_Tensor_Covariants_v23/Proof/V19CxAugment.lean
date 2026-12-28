import Proof.V19CxFlasqueCube

/-! The augmentation identifies the source with the sections on the ambient open. -/

noncomputable section

namespace IsoComm.V19.Cech.Direct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

variable {X : Scheme.{0}} {t d : ℕ}

open Cx

variable {R : Type} [CommRing R] {W : X.Opens} {M N : X.Modules}
  (a : R →+* Γ(X, W)) (U : Fin t → X.Opens)

abbrev initial (t : ℕ) : Cell t 0 := ⟨∅,rfl⟩
abbrev vertex (i : Fin t) : Cell t 1 := ⟨{i},Finset.card_singleton _⟩

lemma initial_unique (D : Cell t 0) : D = initial t := Subtype.ext (Finset.card_eq_zero.mp D.property)

lemma vertex_onto (D : Cell t 1) : ∃ i, vertex i = D := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp D.property
  exact ⟨i,Subtype.ext hi.symm⟩

lemma face_vertex (i : Fin t) : face W U (vertex i).val = W ⊓ U i := by simp [face]

lemma d_vertex {C : Cube R t} (x : C.Term 0) (i : Fin t) :
    C.d 0 x (vertex i) = C.map (D:=∅) (Finset.empty_subset {i}) (x (initial t)) := by
  have ha : away (C:=C) x i := by
    intro D hi
    rw [initial_unique D] at hi
    exact (Finset.notMem_empty i hi).elim
  have h := one_face ha (initial t) (Finset.notMem_empty i)
  rw [show sign R (insert i (initial t).val) i = 1 by rw [sign,Finset.filter_insert]; simp,
    one_smul] at h
  exact h

def aug (M : X.Modules) : space M a →ₗ[R] (cube a U M).Term 0 :=
  LinearMap.pi fun D => res M (a:=a) (b:=faceRing a U D.val) inf_le_left (fun _ => rfl)

lemma aug_bijective (M : X.Modules) : Function.Bijective (aug a U M) := by
  have e : face W U ∅ = W := face_empty U
  constructor
  · intro x y he
    exact raw_injective M e (congrFun he (initial t))
  intro y
  refine ⟨raw M e.ge (y (initial t)),funext fun D => ?_⟩
  rw [initial_unique D]
  exact (raw_raw M e.ge e.le _).trans (raw_self M _)

lemma d_aug (x : space M a) (i : Fin t) :
    (cube a U M).d 0 (aug a U M x) (vertex i) =
      raw M (show face W U (vertex i).val ≤ W from inf_le_left) x := by
  rw [d_vertex]
  exact raw_raw M (V:=face W U ∅) _ _ x

lemma aug_map (φ : M ⟶ N) (x : space M a) :
    (toCube a U φ).degree 0 (aug a U M x) = aug a U N (act φ a x) :=
  funext fun _ => (raw_hom φ _ _).symm

lemma vertex_cover (h : W ≤ iSup U) : W ≤ ⨆ i, face W U (vertex i).val := by
  rw [show (fun i => face W U (vertex i).val) = fun i => W ⊓ U i from
    funext fun i => face_vertex U i,← inf_iSup_eq]
  exact le_inf le_rfl h

theorem d0_injective (M : X.Modules) (h : W ≤ iSup U) :
    Function.Injective ((cube a U M).d 0) := by
  intro x y e
  obtain ⟨x,rfl⟩ := (aug_bijective a U M).2 x
  obtain ⟨y,rfl⟩ := (aug_bijective a U M).2 y
  apply congrArg (aug a U M)
  apply local_eq (M:=M) _ (fun i => inf_le_left) (vertex_cover U h)
  intro i
  simpa only [d_aug] using! congrFun e (vertex i)

end IsoComm.V19.Cech.Direct

