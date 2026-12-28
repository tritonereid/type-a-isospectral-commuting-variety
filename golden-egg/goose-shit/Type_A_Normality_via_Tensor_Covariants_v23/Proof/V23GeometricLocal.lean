import Proof.V23McKayCube

/-! # Local morphisms of sheaves on an open subset -/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory
open Scheme.Modules Cech.Direct Cx
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000

variable {X : Scheme.{0}} (T M : X.Modules) (U : X.Opens)

def localMaps : AddSubgroup (∀ V : X.Opens, PLift (V ≤ U) → (Γ(T,V) →ₗ[Γ(X,V)] Γ(M,V))) where
  carrier := { f | ∀ {V W : X.Opens} (hV : V ≤ U) (h : W ≤ V) (x : Γ(T,V)),
    f W ⟨h.trans hV⟩ (raw T h x) = raw M h (f V ⟨hV⟩ x) }
  zero_mem' := fun _ _ _ => (map_zero (raw M _).hom).symm
  add_mem' := by
    intro f g hf hg V W hV h x
    exact (congrArg₂ (· + ·) (hf hV h x) (hg hV h x)).trans (map_add (raw M h).hom _ _).symm
  neg_mem' := by
    intro f hf V W hV h x
    exact (congrArg Neg.neg (hf hV h x)).trans (map_neg (raw M h).hom _).symm

abbrev Local := ↥(localMaps T M U)

namespace Local
variable {T M U} {V W : X.Opens} {N : X.Modules}

abbrev app (f : Local T M U) {V : X.Opens} (hV : V ≤ U) := f.val V ⟨hV⟩

lemma ext {f g : Local T M U}
    (h : ∀ V : X.Opens, ∀ hV : V ≤ U, ∀ x : Γ(T,V), f.val V ⟨hV⟩ x = g.val V ⟨hV⟩ x) : f = g :=
  Subtype.ext (funext fun V => funext fun hV => LinearMap.ext (h V hV.down))

def restrict (h : V ≤ U) : Local T M U →ₗ[ℤ] Local T M V :=
  AddMonoidHom.toIntLinearMap (show Local T M U →+ Local T M V from {
    toFun f := ⟨fun W hW => f.val W ⟨hW.down.trans h⟩,fun hW => f.property (hW.trans h)⟩
    map_zero' := rfl
    map_add' _ _ := rfl })

def post (g : M ⟶ N) : Local T M U →ₗ[ℤ] Local T N U :=
  AddMonoidHom.toIntLinearMap (show Local T M U →+ Local T N U from {
    toFun f := ⟨fun V hV => (g.val.app (.op V)).hom.comp (f.val V hV),by
      intro V W hV h x
      exact (congrArg (g.app W) (f.property hV h x)).trans (raw_hom g h _).symm⟩
    map_zero' := by
      apply ext
      intro V hV x
      exact map_zero (g.app V).hom
    map_add' f f' := by
      apply ext
      intro V hV x
      exact map_add (g.app V).hom _ _ })

def global (g : T ⟶ M) (U : X.Opens) : Local T M U :=
  ⟨fun V _ => (g.val.app (.op V)).hom,fun _ h x => (raw_hom g h x).symm⟩

def topEquiv (T M : X.Modules) (h : ⊤ ≤ U) : (T ⟶ M) ≃ₗ[ℤ] Local T M U :=
  AddEquiv.toIntLinearEquiv (show (T ⟶ M) ≃+ Local T M U from {
    toFun g := global g U
    invFun f := ⟨{
      app V := ModuleCat.ofHom (f.val V.unop ⟨le_top.trans h⟩)
      naturality := by
        intro V W e
        ext x
        exact f.property (le_top.trans h) (leOfHom e.unop) x }⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl })

variable {t : ℕ} (T M : X.Modules) (U : Fin t → X.Opens)

def cube : Cube ℤ t where
  obj D := Local T M (face ⊤ U D)
  map h := restrict (face_mono U h)
  refl _ := rfl
  trans _ _ _ := rfl

def toCube {M N : X.Modules} (g : M ⟶ N) : (cube T M U).Hom (cube T N U) where
  app _ := post g
  natural _ _ := rfl

end Local
end IsoComm.V19.Hilb.Geometric
