import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.QuasiIso

/-!
# Lifting modulo a subcomplex

If a cochain in a complex has differential in a subcomplex and can be moved
into this subcomplex by a coboundary, the inclusion is a quasi-isomorphism.
We use this criterion for both augmentations of a first-quadrant double complex.
-/

noncomputable section
namespace IsoComm.V19.Cech.Direct
open CategoryTheory HomologicalComplex
variable {R : Type} [CommRing R]
set_option maxHeartbeats 400000

private lemma quasi_short {S T : ShortComplex (ModuleCat.{0} R)} (f : S ⟶ T)
    (hi : ∀ x : S.X₂, S.g x = 0 → ∀ y : T.X₁, T.f y = f.τ₂ x → ∃ u, S.f u = x)
    (hs : ∀ y : T.X₂, T.g y = 0 → ∃ (x : S.X₂) (z : T.X₁),
      S.g x = 0 ∧ T.f z = f.τ₂ x - y) : ShortComplex.QuasiIso f := by
  let u := (default : ShortComplex.LeftHomologyMapData f S.moduleCatLeftHomologyData
    T.moduleCatLeftHomologyData)
  let a := S.moduleCatToCycles.range.mkQ
  let b := T.moduleCatToCycles.range.mkQ
  have e (x : S.g.hom.ker) : u.φH (a x) = b (u.φK x) := by
    exact congrArg (fun g => g x) u.commπ
  have h (x : S.g.hom.ker) : ((u.φK x : T.g.hom.ker)).val = f.τ₂ x.val := by
    exact congrArg (fun g => g x) u.commi
  rw [u.quasiIso_iff]
  have hb : Function.Bijective u.φH.hom := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro c hc
      obtain ⟨x,rfl⟩ := S.moduleCatToCycles.range.mkQ_surjective c
      change u.φH (a x) = 0 at hc
      rw [e] at hc
      unfold b at hc
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hc
      obtain ⟨y,hy⟩ := hc
      obtain ⟨z,hz⟩ := hi x.val x.property y ((congrArg Subtype.val hy).trans (h x))
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact ⟨z,Subtype.ext hz⟩
    · intro c
      obtain ⟨y,rfl⟩ := T.moduleCatToCycles.range.mkQ_surjective c
      obtain ⟨x,z,hx,hz⟩ := hs y.val y.property
      refine ⟨a ⟨x,hx⟩,?_⟩
      change u.φH (a ⟨x,hx⟩) = b y
      rw [e]
      apply (Submodule.Quotient.eq _).mpr
      refine ⟨z,Subtype.ext ?_⟩
      change T.f z = (u.φK ⟨x,hx⟩ : T.g.hom.ker).val - y.val
      rw [h]
      exact hz
  exact (LinearEquiv.ofBijective u.φH.hom hb).toModuleIso.isIso_hom

variable {K L : CochainComplex (ModuleCat.{0} R) ℕ}

theorem quasi_of_lift (f : K ⟶ L)
    (hi : ∀ n, Function.Injective (f.f n))
    (hl : ∀ n (y : L.X n), (∃ x, f.f (n+1) x = L.d n (n+1) y) →
      ∃ (u : K.X n) (z : L.X (n-1)), y = f.f n u + L.d (n-1) n z) :
    QuasiIso f := by
  constructor
  intro n
  rw [quasiIsoAt_iff' f (n-1) n (n+1) (by cases n <;> simp) (by simp)]
  have comm (i j : ℕ) (x : K.X i) : L.d i j (f.f i x) = f.f j (K.d i j x) :=
    congrArg (fun g => g x) (f.comm i j)
  have dd (i j k : ℕ) (z : L.X i) : L.d j k (L.d i j z) = 0 :=
    congrArg (fun g => g z) (L.d_comp_d i j k)
  apply quasi_short
  · intro x _ y hy
    change L.d (n-1) n y = f.f n x at hy
    cases n with
    | zero =>
      have he : L.d 0 0 = 0 := L.shape _ _ (by simp)
      exact ⟨0,(map_zero _).trans (hi 0 ((map_zero _).trans (hy.symm.trans
        (congrArg (fun g => g y) he)).symm))⟩
    | succ n =>
      change L.d n (n+1) y = f.f (n+1) x at hy
      obtain ⟨u,z,hz⟩ := hl n y ⟨x,hy.symm⟩
      refine ⟨u,hi _ ?_⟩
      rw [hz,map_add,dd,add_zero,comm] at hy
      exact hy
  · intro (y : L.X n) hy
    obtain ⟨u,z,hz⟩ := hl n y ⟨0,(map_zero _).trans hy.symm⟩
    refine ⟨u,-z,hi (n+1) ?_,?_⟩
    · change L.d n (n+1) y = 0 at hy
      rw [hz,map_add,dd,add_zero,comm] at hy
      exact hy.trans (map_zero _).symm
    · change L.d (n-1) n (-z) = f.f n u - y
      rw [hz,map_neg,sub_add_cancel_left]

end IsoComm.V19.Cech.Direct
