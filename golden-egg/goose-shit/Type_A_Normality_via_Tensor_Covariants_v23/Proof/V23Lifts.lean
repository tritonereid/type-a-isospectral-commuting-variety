import Proof.V23Epi

/-! # Lifting a section along an epimorphism on finitely many principal opens -/

noncomputable section
namespace IsoComm.V19.Cech.Direct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
variable {X : Scheme.{0}} {M N : X.Modules} (φ : M ⟶ N) [Epi φ] (W : X.Opens)
  (hW : IsAffineOpen W) (x : Γ(N, W))

include hW

lemma one_lift (p : W) : ∃ r : Γ(X, W), p.val ∈ X.basicOpen r ∧
    ∃ y : Γ(M, X.basicOpen r), φ.app _ y =
      N.presheaf.map (homOfLE (X.basicOpen_le r)).op x := by
  let g := (SheafOfModules.toSheaf X.ringCatSheaf).map φ
  have hg := (TopCat.Sheaf.isLocallySurjective_iff_epi (X := X.toTopCat) g).mpr (forget_epi φ)
  obtain ⟨V,hV,⟨t,ht⟩,hp⟩ := (TopCat.Presheaf.isLocallySurjective_iff g.hom).mp hg W x p.val p.property
  obtain ⟨r,hr,hrp⟩ := hW.exists_basicOpen_le ⟨p.val,hp⟩ p.property
  refine ⟨r,hrp,M.presheaf.map (homOfLE hr).op t,?_⟩
  exact (PresheafOfModules.naturality_apply φ.val (homOfLE hr).op t).trans
    ((congrArg (N.presheaf.map (homOfLE hr).op) ht).trans
      (N.val.map_comp_apply (homOfLE hV).op (homOfLE hr).op x).symm)

theorem local_lifts : ∃ (t : ℕ) (r : Fin t → Γ(X, W)), W ≤ ⨆ i, X.basicOpen (r i) ∧
    ∀ i, ∃ y : Γ(M, X.basicOpen (r i)), φ.app _ y =
      N.presheaf.map (homOfLE (X.basicOpen_le (r i))).op x := by
  choose r hr h using one_lift φ W hW x
  obtain ⟨s,hs⟩ := hW.isCompact.elim_finite_subcover
    (fun i : W => (X.basicOpen (r i) : Set X)) (fun _ => (X.basicOpen _).isOpen)
    (fun p hp => Set.mem_iUnion.mpr ⟨⟨p,hp⟩,hr _⟩)
  let e := (Fintype.equivFin s).symm
  refine ⟨_,fun i => r (e i),?_,fun i => h _⟩
  intro p hp
  obtain ⟨i,hi,hp'⟩ := Set.mem_iUnion₂.mp (hs hp)
  obtain ⟨k,hk⟩ := e.surjective ⟨i,hi⟩
  exact Opens.mem_iSup.mpr ⟨k,by dsimp only; rw [hk]; exact hp'⟩

end IsoComm.V19.Cech.Direct
