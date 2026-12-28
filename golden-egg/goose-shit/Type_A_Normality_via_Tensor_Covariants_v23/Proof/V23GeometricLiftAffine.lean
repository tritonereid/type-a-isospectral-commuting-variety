import Proof.V19CxAffineShift
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-!
# Lifting sections in extensions by a quasi-coherent sheaf

A compatible family in degree one glues for any sheaf. One can see this
by embedding it into an injective, gluing there and using separatedness
in the next term of the resolution. Together with the vanishing of
Čech degree one on principal covers, this gives the surjectivity needed
for extensions on an affine open.
-/

noncomputable section
namespace IsoComm.V19.Cech.Direct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Cx
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {X : Scheme.{0}} {t : ℕ} {R : Type} [CommRing R] {W : X.Opens}
  (a : R →+* Γ(X,W)) (U : Fin t → X.Opens) {M : X.Modules}

lemma glue_degree_one (hc : W ≤ iSup U) (I : InjectiveResolution M)
    (x : (cube a U M).Term 1) (hx : (cube a U M).d 1 x = 0) :
    ∃ y, (cube a U M).d 0 y = x := by
  let f : (cube a U M).Hom (cube a U (I.cocomplex.X 0)) := toCube a U (I.ι.f 0)
  let g := toCube a U (I.cocomplex.d 0 1)
  have he (d : ℕ) : Function.Exact (f.degree d) (g.degree d) := by
    intro z
    constructor
    · intro hz
      have e (D : Cell t d) : ∃ w : (cube a U M).obj D.val,
          f.app D.val w = z D := (exact_zero I _ (z D)).mp (congrFun hz D)
      choose w hw using e
      exact ⟨w,funext hw⟩
    rintro ⟨w,rfl⟩
    exact funext fun D => (exact_zero I _ _).mpr ⟨w D,rfl⟩
  obtain ⟨z,hz⟩ := flasque_exact a U (injective_flasque (I.cocomplex.X 0))
    0 (f.degree 1 x) (by rw [f.comm,hx,map_zero])
  have hz' : g.degree 0 z = 0 := by
    apply d0_injective a U (I.cocomplex.X 1) hc
    rw [g.comm,hz,(he 1 _).mpr ⟨x,rfl⟩,map_zero]
  obtain ⟨w,rfl⟩ := (he 0 _).mp hz'
  refine ⟨w,mono_cell a U (I.ι.f 0) 1 ?_⟩
  exact (f.comm 0 w).symm.trans hz

variable {S : ShortComplex X.Modules}

lemma lift_section (h : S.ShortExact) (hA : Exact (cube a U S.X₁))
    (hU : ∀ i, U i ≤ W) (hc : W ≤ iSup U)
    (x : Γ(S.X₃,W)) (hl : ∀ i, ∃ y : Γ(S.X₂,U i), S.g.app _ y = raw S.X₃ (hU i) x) :
    ∃ y : Γ(S.X₂,W), S.g.app _ y = x := by
  let := h.mono_f
  obtain ⟨y,hy⟩ := vertex_lifts (S:=S) a U x hU hl
  let f := toCube a U S.f
  let g := toCube a U S.g
  let A := cube a U S.X₁
  let B := cube a U S.X₂
  let C := cube a U S.X₃
  have hex (d : ℕ) : Function.Exact (f.degree d) (g.degree d) := exact_cell a U h d
  have hf (d : ℕ) : Function.Injective (f.degree d) := mono_cell a U S.f d
  obtain ⟨u,hu⟩ := (hex 2 (B.d 1 y)).mp (by rw [← g.comm,hy,C.d_d])
  have e : A.d 2 u = 0 := by
    apply hf
    rw [← f.comm,hu,B.d_d,map_zero]
  obtain ⟨v,hv⟩ := hA 1 u e
  obtain ⟨z,hz⟩ := glue_degree_one a U hc (injectiveResolution S.X₂)
    (y - f.degree 1 v) (by rw [map_sub,f.comm,hv,hu,sub_self])
  have hk : C.d 0 (g.degree 0 z) = C.d 0 (aug a U S.X₃ x) := by
    rw [g.comm,hz,map_sub,hy,(hex _ _).mpr ⟨v,rfl⟩,sub_zero]
  obtain ⟨z,rfl⟩ := (aug_bijective a U S.X₂).2 z
  rw [aug_map] at hk
  exact ⟨z,(aug_bijective a U S.X₃).1 (d0_injective a U S.X₃ hc hk)⟩

theorem onto_of_qc (h : S.ShortExact) [S.X₁.IsQuasicoherent]
    (W : X.Opens) (hW : IsAffineOpen W) : Function.Surjective (S.g.app W) := by
  intro x
  let := h.epi_g
  obtain ⟨t,r,hc,hl⟩ := local_lifts S.g W hW x
  exact lift_section _ _ h (qc_good _ W hW t r hc)
    (fun i => X.basicOpen_le (r i)) hc x hl

end IsoComm.V19.Cech.Direct
