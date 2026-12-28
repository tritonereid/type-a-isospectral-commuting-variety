import Proof.V19CovPuncAbove

/-!
# Classification of marked families with given Hilbert–Chow image
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open Hilb.Frame Hilb.Smooth Cx Coloring
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {n m : ℕ} {k T B ι : Type}
    [Field k] [Algebra ℂ k] [CommRing T] [Algebra k T] [Algebra ℂ T] [IsScalarTower ℂ k T]
    [Fintype ι] {c : ι → Fin 2 → k} {v : Fin m → ι}
    (u : R n m →ₐ[ℂ] k) (hc : Function.Injective c) (hs : Function.Surjective v)
    (hv : ∀ j, c (v j) = tuple u j)

abbrev Above (u : R n m →ₐ[ℂ] k) (T : Type) [CommRing T] [Algebra k T] [Algebra ℂ T] :=
  {F : Global.Points n m T // above u F}

def restore (I : Fibre T c (multiplicities v)) : Global.Family n T :=
  ⟨I.val, fun i => algebraMap k T (u (zx m i)), fun i => algebraMap k T (u (zy m i))⟩

omit [Algebra ℂ T] [IsScalarTower ℂ k T] in
include hc in
lemma restore_good (I : Fibre T c (multiplicities v)) : (restore u I).Good m := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℂ k).injective
  exact profile_good hc I.property

variable (T) [IsReduced T]

def aboveEquiv (hc : Function.Injective c) (hs : Function.Surjective v)
    (hv : ∀ j, c (v j) = tuple u j) : Above u T ≃ Fibre T c (multiplicities v) where
  toFun F := ⟨_, ((above_iff F.val u hc hs hv).mp F.property).2⟩
  invFun I := ⟨(Global.classify n m T).symm ⟨restore u I, restore_good u hc I⟩, by
    rw [above_iff _ u hc hs hv, Equiv.apply_symm_apply]
    exact ⟨fun i => ⟨rfl,rfl⟩,I.property⟩⟩
  left_inv F := by
    apply Subtype.ext
    apply (Global.classify n m T).injective
    dsimp only
    rw [Equiv.apply_symm_apply]
    have h := ((above_iff F.val u hc hs hv).mp F.property).1
    exact Subtype.ext (Global.Family.ext rfl (funext fun i => (h i).1.symm)
      (funext fun i => (h i).2.symm))
  right_inv I := by
    apply Subtype.ext
    dsimp only
    rw [Equiv.apply_symm_apply]
    rfl

variable {T} [CommRing B] [Algebra k B] [Algebra ℂ B] [IsScalarTower ℂ k B] [IsReduced B]

lemma above_natural (F : Above u T) (G : Above u B) (g : T →ₐ[k] B)
    (h : G.val = Global.pull F.val (g.restrictScalars ℂ)) :
    aboveEquiv B u hc hs hv G = onFibre g hc (aboveEquiv T u hc hs hv F) := by
  apply Subtype.ext
  change (Global.classify n m B G.val).val.I = _
  rw [h,Global.classify_natural]
  rfl

end IsoComm.V19.Hilb.Punctual
