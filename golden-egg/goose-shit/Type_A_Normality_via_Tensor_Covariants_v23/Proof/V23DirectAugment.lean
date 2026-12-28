import Proof.V23DirectGrid
import Proof.V23DirectRestriction
import Proof.V19CxNerveCochain

/-!
# The two canonical augmentations to the Čech double complex

One restricts sections of the injective resolution to singleton opens.
The other embeds the original sheaf into the degree-zero injective on
every nonempty intersection. Each is a quasi-isomorphism.
-/

noncomputable section
namespace IsoComm.V19.Cech.Direct
open AlgebraicGeometry CategoryTheory Cx Nerve
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 70000

variable {X : Scheme.{0}} {R : Type} [CommRing R] {W : X.Opens} {t : ℕ}
  (a : R →+* Γ(X, W)) (U : Fin t → X.Opens)
  {M : X.Modules} (I : InjectiveResolution M)

abbrev resolvedSections := ((secFunctor a).mapHomologicalComplex _).obj I.cocomplex
abbrev cochains (M : X.Modules) := derivedSections (diagram (cube a U M))

def secEdge : Grid.Edge (resolvedSections a I) (grid a U I) where
  app j := ((cube a U (I.cocomplex.X j)).d 0).comp (aug a U (I.cocomplex.X j))
  cycle j x := (cube a U (I.cocomplex.X j)).d_d 0 _
  comm j (x : space (I.cocomplex.X j) a) := by
    let f := I.cocomplex.d j (j+1)
    change (-1:R)^0 • (toCube a U f).degree 1
        ((cube a U _).d 0 (aug a U _ x)) =
      (cube a U _).d 0 (aug a U _ (act f a x))
    rw [pow_zero,one_smul,← Cube.Hom.comm,aug_map]

theorem sec_quasi (hc : W ≤ iSup U) : QuasiIso (secEdge a U I).inclusion := by
  apply Grid.Edge.quasi
  · intro j x hx
    obtain ⟨z,hz⟩ := flasque_exact a U (injective_flasque (I.cocomplex.X j)) 0 x hx
    obtain ⟨y,rfl⟩ := (aug_bijective a U _).2 z
    exact ⟨y,hz⟩
  · intro j
    exact (d0_injective a U _ hc).comp (aug_bijective a U _).1
  · exact horizontal_exact a U I

def cechEdge : Grid.Edge (cochains a U M) (grid a U I).swap where
  app i := ((toCube a U (I.ι.f 0)).degree (i+1)).comp
    (sectionEquiv (cube a U M) i).toLinearMap
  cycle i x := by
    change (-1:R)^i • (toCube a U (I.cocomplex.d 0 1)).degree (i+1)
      ((toCube a U (I.ι.f 0)).degree (i+1) (sectionEquiv (cube a U M) i x)) = 0
    rw [act_comp,I.ι_f_zero_comp_complex_d,act_zero,smul_zero]
  comm i x := by
    exact ((toCube a U (I.ι.f 0)).comm (i+1) _).trans
      (congrArg ((toCube a U (I.ι.f 0)).degree (i+1+1)) (section_d (cube a U M) i x).symm)

abbrev fromCech : cochains a U M ⟶ (grid a U I).total :=
  (cechEdge a U I).inclusion ≫ (grid a U I).swapIso.hom

theorem cech_quasi [M.IsQuasicoherent]
    (hf : ∀ D : Finset (Fin t), D.Nonempty → IsAffineOpen (face W U D)) :
    QuasiIso (fromCech a U I) := by
  have : QuasiIso (cechEdge a U I).inclusion := by
    apply Grid.Edge.quasi
    · intro i (x : (cube a U (I.cocomplex.X 0)).Term (i+1)) hx
      let d := (toCube a U (I.cocomplex.d 0 1)).degree (i+1)
      change (-1:R)^i • d x = 0 at hx
      have h : d x = 0 := by rw [← sign_twice (R:=R) i (d x),hx,smul_zero]
      have he (D : Cell t (i+1)) : ∃ z : (cube a U M).obj D.val,
          (toCube a U (I.ι.f 0)).app D.val z = x D :=
        (exact_zero I _ (x D)).mp (congrFun h D)
      choose z hz using he
      obtain ⟨y,hy⟩ := (sectionEquiv (cube a U M) i).surjective z
      refine ⟨y,?_⟩
      change (toCube a U (I.ι.f 0)).degree (i+1) (sectionEquiv (cube a U M) i y) = x
      rw [hy]
      exact funext hz
    · intro i
      exact (mono_cell a U (I.ι.f 0) (i+1)).comp (sectionEquiv _ _).injective
    · exact vertical_exact a U I hf
  unfold fromCech
  infer_instance

end IsoComm.V19.Cech.Direct
