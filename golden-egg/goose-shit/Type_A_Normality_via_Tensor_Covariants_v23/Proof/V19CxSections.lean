import Proof.V19CxFlasque
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! Section modules over a fixed coefficient ring. -/

noncomputable section

namespace IsoComm.V19.Cech.Direct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

variable {X : Scheme.{0}} {t d : ℕ}

variable {R : Type} [CommRing R] {W U V Z : X.Opens}
variable (M : X.Modules)

abbrev ringRes (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

abbrev raw (h : V ≤ U) : Γ(M, U) ⟶ Γ(M, V) :=
  M.presheaf.map (homOfLE h).op

lemma raw_raw (h : V ≤ U) (k : W ≤ V) (x : Γ(M, U)) :
    raw M k (raw M h x) = raw M (k.trans h) x := by
  exact (M.presheaf.map_comp_apply (homOfLE h).op (homOfLE k).op x).symm

lemma raw_self (x : Γ(M, U)) : raw M le_rfl x = x := by
  change M.presheaf.map (𝟙 (op U)) x = x
  rw [M.presheaf.map_id]
  rfl

lemma raw_injective (h : V = U) :
    Function.Injective (raw M h.le) := by
  subst V
  exact Function.LeftInverse.injective (g:=id) (fun x => raw_self M x)

lemma ringRes_ringRes (h : V ≤ U) (k : W ≤ V) (r : Γ(X, U)) :
    ringRes k (ringRes h r) = ringRes (k.trans h) r := by
  exact (X.presheaf.map_comp_apply (homOfLE h).op (homOfLE k).op r).symm

lemma ringRes_self (r : Γ(X, U)) : ringRes le_rfl r = r := by
  change X.presheaf.map (𝟙 (op U)) r = r
  rw [X.presheaf.map_id]
  rfl

abbrev space (a : R →+* Γ(X, U)) : ModuleCat R :=
  (ModuleCat.restrictScalars a).obj (M.val.obj (op U))

def res {a : R →+* Γ(X, U)} {b : R →+* Γ(X, V)}
    (h : V ≤ U) (e : ∀ r, ringRes h (a r) = b r) :
    space M a →ₗ[R] space M b where
  toFun x := raw M h x
  map_add' x y := map_add (raw M h).hom (x : Γ(M, U)) (y : Γ(M, U))
  map_smul' r x := by
    change M.presheaf.map (homOfLE h).op (a r • (x : Γ(M, U))) =
      b r • raw M h x
    rw [← e]
    exact M.map_smul _ _ _

end IsoComm.V19.Cech.Direct

