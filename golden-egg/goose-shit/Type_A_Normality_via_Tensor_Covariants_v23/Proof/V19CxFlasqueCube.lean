import Proof.V19CxSectionCube

/-! Extension with prescribed zero restrictions and exactness for flasque sheaves. -/

noncomputable section

namespace IsoComm.V19.Cech.Direct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

variable {X : Scheme.{0}} {t d : ℕ}

variable {M : X.Modules} {W V : X.Opens} {ι : Type}

theorem glue (U : ι → X.Opens) (p : ∀ i, U i ≤ W) (h : W ≤ iSup U)
    (s : ∀ i, Γ(M, U i))
    (hs : ∀ i j, raw M (show U i ⊓ U j ≤ U i from inf_le_left) (s i) =
      raw M inf_le_right (s j)) :
    ∃ x : Γ(M, W), ∀ i, raw M (p i) x = s i := by
  exact (TopCat.Sheaf.existsUnique_gluing' ⟨_, M.isSheaf⟩ U W
    (fun i => homOfLE (p i)) h s hs).exists

theorem local_eq (U : ι → X.Opens) (p : ∀ i, U i ≤ W) (h : W ≤ iSup U)
    {x y : Γ(M, W)} (he : ∀ i, raw M (p i) x = raw M (p i) y) : x = y :=
  TopCat.Sheaf.eq_of_locally_eq' ⟨_, M.isSheaf⟩ U W (fun i => homOfLE (p i)) h x y he

theorem extend (hM : Flasque M) (k : V ≤ W) (U : ι → X.Opens) (p : ∀ i, U i ≤ W)
    (x : Γ(M, V)) (hx : ∀ i (L : X.Opens) (q : L ≤ V), L ≤ U i → raw M q x = 0) :
    ∃ y : Γ(M, W), raw M k y = x ∧ ∀ i, raw M (p i) y = 0 := by
  let T : Option ι → X.Opens
    | none => V
    | some i => U i
  let s : ∀ i, Γ(M, T i)
    | none => x
    | some _ => 0
  have e : ∀ i, T i ≤ W
    | none => k
    | some i => p i
  have eq (i j : Option ι) :
      raw M (show T i ⊓ T j ≤ T i from inf_le_left) (s i) = raw M inf_le_right (s j) := by
    cases i <;> cases j
    · rfl
    · rename_i j
      exact (hx j _ inf_le_left inf_le_right).trans (map_zero (raw M inf_le_right).hom).symm
    · rename_i i
      exact (map_zero (raw M inf_le_left).hom).trans (hx i _ inf_le_right inf_le_left).symm
    · exact (map_zero (raw M inf_le_left).hom).trans (map_zero (raw M inf_le_right).hom).symm
  obtain ⟨z,hz⟩ := glue T (fun i => le_iSup T i) le_rfl s eq
  obtain ⟨y,hy⟩ := hM (homOfLE (iSup_le e)) z
  have es (i : Option ι) : raw M (e i) y = s i := by
    rw [← hz,← hy]
    exact (raw_raw M (iSup_le e) _ _).symm
  exact ⟨y,es none,fun i => es (some i)⟩

theorem flasque_exact {R : Type} [CommRing R] (a : R →+* Γ(X, W))
    (U : Fin t → X.Opens) (hM : Flasque M) : Exact (cube a U M) := by
  apply Extends.exact
  intro D j A x hx
  let T (i : ↥A) := face W U (insert i.val D)
  obtain ⟨y,hy,e⟩ := extend (M:=M) hM
    (face_mono U (Finset.subset_insert j D)) T
    (fun i => face_mono U (Finset.subset_insert i.val D)) x (by
      intro i L q hL
      have le : L ≤ face W U (insert i.val (insert j D)) := by
        rw [face_insert]
        apply le_inf _ q
        unfold T at hL
        rw [face_insert] at hL
        exact hL.trans inf_le_left
      have z : raw M (face_mono U (Finset.subset_insert i.val (insert j D))) x = 0 :=
        hx i.val i.property
      exact (raw_raw M _ le x).symm.trans ((congrArg (raw M le) z).trans
        (map_zero (raw M le).hom)))
  exact ⟨y,hy,fun i hi => e ⟨i,hi⟩⟩

end IsoComm.V19.Cech.Direct

