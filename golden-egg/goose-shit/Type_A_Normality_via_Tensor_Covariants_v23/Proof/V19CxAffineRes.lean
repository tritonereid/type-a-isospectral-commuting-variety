import Proof.V19CxAffineSec

/-! Localization of sections of quasi-coherent sheaves on affine opens. -/

noncomputable section

namespace IsoComm.V19.Cech.Direct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

variable {X : Scheme.{0}} {t d : ℕ}

variable {R : Type} [CommRing R] {U V : X.Opens} (M : X.Modules)
  [M.IsQuasicoherent] (h : IsAffineOpen U)

include h in
private theorem primary (r : Γ(X, U)) (k : V ≤ U) (e : V = X.basicOpen r) :
    IsLocalizedModule.Away r (res M (a:=RingHom.id _) (b:=ringRes k)
      k (fun _ => rfl)) := by
  subst V
  suffices aux : ∀ (a : Γ(X, U) →+* Γ(X, U)) (e : ∀ r, a r = r),
      IsLocalizedModule.Away r (res M (a:=a) (b:=ringRes (X.basicOpen_le r))
        (X.basicOpen_le r) (fun s => congrArg _ (e s))) from aux _ (fun _ => rfl)
  intro a e
  have eq : a = ringRes le_rfl := RingHom.ext (fun s => (e s).trans (ringRes_self s).symm)
  subst a
  exact inBase_local M h r

include h in
theorem res_local {a : R →+* Γ(X, U)} {b : R →+* Γ(X, V)}
    (k : V ≤ U) (e : ∀ s, ringRes k (a s) = b s) (r : R) (he : V = X.basicOpen (a r)) :
    IsLocalizedModule.Away r (res M k e) := by
  have eq : b = (ringRes k).comp a := RingHom.ext fun s => (e s).symm
  subst b
  let A := Γ(X, U)
  let L := space M (RingHom.id Γ(X, U))
  let N := space M (ringRes k)
  let f : L →ₗ[Γ(X, U)] N := res M k (fun _ => rfl)
  let := a.toAlgebra
  let := Module.compHom L a
  let := Module.compHom N a
  let : IsScalarTower R Γ(X, U) L := .of_algebraMap_smul fun _ _ => rfl
  let : IsScalarTower R Γ(X, U) N := .of_algebraMap_smul fun _ _ => rfl
  exact IsLocalizedModule.restrictScalars_powers r f (h:=primary M h _ k he)

end IsoComm.V19.Cech.Direct

