import Proof.V24FlatSky

/-! # Universal property of the direct image from a point -/

noncomputable section
namespace IsoComm.V23.FlatPull
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
open Scheme.Modules IsoComm.V23.Support
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 72000
variable {X Y : Scheme.{0}} {M L : X.Modules} {U V : X.Opens} (x : X)
variable (N : ModuleCat.{0} (X.presheaf.stalk x))

structure Model (J : X.Modules) where
  read (U : X.Opens) : Γ(J,U) ≃+ (PLift (x ∈ U) → N)
  read_res {U V : X.Opens} (i : V ⟶ U) (s : Γ(J,U)) (hx : x ∈ V) :
    read V (J.presheaf.map i.op s) ⟨hx⟩ = read U s ⟨i.le hx⟩
  read_smul (U : X.Opens) (r : Γ(X,U)) (s : Γ(J,U)) (hx : x ∈ U) :
    read U (r • s) ⟨hx⟩ = X.presheaf.germ U x hx r • read U s ⟨hx⟩

def skyModel : Model x N (sky x N) where
  read _ := AddEquiv.refl _
  read_res _ _ _ := rfl
  read_smul _ _ _ _ := rfl

def pushModel (p : X ⟶ Y) :
    Model (p x) ((ModuleCat.restrictScalars (p.stalkMap x).hom).obj N)
      ((Scheme.Modules.pushforward p).obj (sky x N)) where
  read _ := AddEquiv.refl _
  read_res _ _ _ := rfl
  read_smul U r s hx := by
    change X.presheaf.germ (p ⁻¹ᵁ U) x hx (p.app U r) • s ⟨hx⟩ =
      p.stalkMap x (Y.presheaf.germ U (p x) hx r) • s ⟨hx⟩
    rw [p.germ_stalkMap_apply]

lemma stalk_smul (F : X.Modules) (U : X.Opens) (hx : x ∈ U)
    (a : Γ(X, U)) (m : Γ(F, U)) :
    F.presheaf.germ U x hx (a • m) = X.presheaf.germ U x hx a •
      (show (linearStalk x).obj F from F.presheaf.germ U x hx m) :=
  PresheafOfModules.germ_smul (R := X.presheaf) F.val x U hx a m

namespace Model
variable {x N} {J : X.Modules} (D : Model x N J)
def value (z : J.presheaf.stalk x) : N :=
  let h := J.presheaf.exists_germ_eq z
  D.read h.choose h.choose_spec.choose_spec.choose ⟨h.choose_spec.choose⟩

lemma value_germ (U : X.Opens) (hx : x ∈ U) (s : Γ(J,U)) :
    D.value (J.presheaf.germ U x hx s) = D.read U s ⟨hx⟩ := by
  let h := J.presheaf.exists_germ_eq (J.presheaf.germ U x hx s)
  obtain ⟨W,hW,i,j,e⟩ := J.presheaf.germ_eq x h.choose_spec.choose hx _ _
    h.choose_spec.choose_spec.choose_spec
  exact (D.read_res i _ hW).symm.trans ((congrArg (fun a => D.read W a ⟨hW⟩) e).trans
    (D.read_res j _ hW))


def eval : (linearStalk x).obj J ⟶ N :=
  ModuleCat.ofHom (X := (linearStalk x).obj J) (Y := N)
    { toFun := D.value
      map_add' := by
        intro z w
        obtain ⟨V,hV,a,rfl⟩ := Presheaf.exists_germ_eq J.presheaf z
        obtain ⟨U,i,hU,b,rfl⟩ := Presheaf.exists_le_germ_eq J.presheaf w hV
        rw [← Presheaf.germ_res_apply J.presheaf (homOfLE i) x hU a]
        erw [← map_add (J.presheaf.germ U x hU).hom, D.value_germ,
          D.value_germ, D.value_germ, map_add]
        rfl
      map_smul' := by
        intro r z
        obtain ⟨V,hV,a,rfl⟩ := Presheaf.exists_germ_eq X.presheaf r
        obtain ⟨U,i,hU,m,rfl⟩ := Presheaf.exists_le_germ_eq J.presheaf z hV
        rw [← Presheaf.germ_res_apply X.presheaf (homOfLE i) x hU a]
        erw [← stalk_smul x J U hU, D.value_germ, D.value_germ, D.read_smul]
        rfl }

end Model
end IsoComm.V23.FlatPull
