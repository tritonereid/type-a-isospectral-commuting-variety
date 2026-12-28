import Proof.V24TautPush

/-!
# Global sections as the kernel of the first Čech differential

This part holds for any module sheaf. Apply an injective resolution
and use the degree-zero exactness of sections of its first kernel.
-/

noncomputable section
namespace IsoComm.V23.Taut
open AlgebraicGeometry CategoryTheory V19.Cx V19.Cech.Direct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000

variable {X : Scheme.{0}} {t : ℕ} {A : Type} [CommRing A] {W : X.Opens}
  (b : A →+* Γ(X, W)) (U : Fin t → X.Opens) (hc : W ≤ iSup U)
  {M N : X.Modules}

def first (M : X.Modules) : space M b →ₗ[A] (cube b U M).Term 1 :=
  ((cube b U M).d 0).comp (aug b U M)

lemma first_closed (x : space M b) : (cube b U M).d 1 (first b U M x) = 0 :=
  Cube.d_d _ _ _

lemma first_natural (f : M ⟶ N) (x : space M b) :
    (toCube b U f).degree 1 (first b U M x) = first b U N (act f b x) := by
  rw [first, first, LinearMap.comp_apply, LinearMap.comp_apply, ← Cube.Hom.comm, aug_map]

include hc in
lemma first_injective (M : X.Modules) : Function.Injective (first b U M) :=
  (d0_injective b U M hc).comp (aug_bijective b U M).1

include hc in
lemma first_exact (M : X.Modules) : Function.Exact (first b U M) ((cube b U M).d 1) := by
  intro x
  refine ⟨fun hx => ?_,?_⟩
  · let I := injectiveResolution M
    let f : M ⟶ I.cocomplex.X 0 := I.ι.f 0
    have : Mono f := inferInstanceAs (Mono (I.ι.f 0))
    let g := I.cocomplex.d 0 1
    have hfx : (cube b U _).d 1 ((toCube b U f).degree 1 x) = 0 := by
      rw [Cube.Hom.comm,hx,map_zero]
    obtain ⟨y,hy⟩ := flasque_exact b U (injective_flasque (I.cocomplex.X 0)) 0 _ hfx
    obtain ⟨y,rfl⟩ := (aug_bijective b U _).2 y
    change first b U _ y = _ at hy
    have hg : act g b y = 0 := by
      apply first_injective b U hc
      rw [map_zero, ← first_natural,hy]
      funext S
      change g.app _ (f.app _ (x S)) = 0
      exact (exact_zero I _ (f.app _ (x S))).mpr ⟨_,rfl⟩
    obtain ⟨z,hz⟩ := (exact_zero I W y).mp hg
    refine ⟨z,?_⟩
    apply mono_cell b U f 1
    rw [first_natural,← hy]
    exact congrArg (first b U _) hz
  · rintro ⟨y,rfl⟩
    exact first_closed b U y

def readGlobal (hc : W ≤ iSup U) (M : X.Modules) :
    space M b ≃ₗ[A] LinearMap.ker ((cube b U M).d 1) :=
  LinearEquiv.ofBijective ((first b U M).codRestrict _ (first_closed b U))
    ⟨fun _ _ h => first_injective b U hc M (congrArg Subtype.val h),by
      rintro ⟨x,hx⟩
      obtain ⟨y,hy⟩ := (first_exact b U hc M x).mp hx
      exact ⟨y,Subtype.ext hy⟩⟩

lemma readGlobal_apply (hc : W ≤ iSup U) (x : space M b) (i : Fin t) :
    (readGlobal b U hc M x).val (vertex i) =
      raw M (show face W U (vertex i).val ≤ W from inf_le_left) x :=
  d_aug b U x i

end IsoComm.V23.Taut
