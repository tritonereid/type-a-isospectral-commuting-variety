import Proof.V24FlatRealize

/-!
# The skyscraper universal property and scalar restriction

We compare the two ways of mapping a module sheaf to a skyscraper at a
point. The construction is compatible with pushforward, permitting a
direct proof of the pullback formula on stalks.
-/

noncomputable section
namespace IsoComm.V23.Ringed
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules
open TopCat Opposite FlatPull Support
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 115000

variable {X Y : Scheme.{0}} {x : X}
variable {N N' : ModuleCat.{0} (X.presheaf.stalk x)}
  {M M' J J' : X.Modules} (D : Model x N J) (D' : Model x N' J')

def readHom (g : M ⟶ J) : (linearStalk x).obj M ⟶ N :=
  (linearStalk x).map g ≫ D.eval

lemma readHom_apply (g : M ⟶ J) (U : X.Opens) (h : x ∈ U) (s : Γ(M,U)) :
    readHom D g (M.presheaf.germ U x h s) = D.read U (g.app U s) ⟨h⟩ := by
  change D.value ((linearStalk x).map g (M.presheaf.germ U x h s)) = _
  rw [Support.stalk_germ]
  exact D.value_germ _ _ _

lemma readHom_realize (a : (linearStalk x).obj M ⟶ N) :
    readHom D (D.realize a) = a := by
  ext z
  obtain ⟨U, h, s, rfl⟩ := M.presheaf.exists_germ_eq z
  exact (readHom_apply D _ U h s).trans (D.realize_apply a U h s)

lemma realize_readHom (g : M ⟶ J) : D.realize (readHom D g) = g := by
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  apply (D.read U).injective
  funext h
  exact (D.realize_apply _ U h.down s).trans (readHom_apply D _ U h.down s)

def skyscraperEquiv (M : X.Modules) : ((linearStalk x).obj M ⟶ N) ≃ (M ⟶ J) where
  toFun := D.realize
  invFun := readHom D
  left_inv := readHom_realize D
  right_inv := realize_readHom D

def overPoint (a : N ⟶ N') : J ⟶ J' :=
  D'.realize (D.eval ≫ a)

lemma overPoint_apply (a : N ⟶ N') (U : X.Opens) (h : x ∈ U) (s : Γ(J,U)) :
    D'.read U ((overPoint D D' a).app U s) ⟨h⟩ = a (D.read U s ⟨h⟩) := by
  refine (D'.realize_apply (D.eval ≫ a) U h s).trans ?_
  exact congrArg (fun t => a t) (D.value_germ U h s)

lemma readHom_comp (g : M ⟶ J) (a : N ⟶ N') :
    readHom D' (g ≫ overPoint D D' a) = readHom D g ≫ a := by
  ext z
  obtain ⟨U, h, s, rfl⟩ := M.presheaf.exists_germ_eq z
  refine (readHom_apply D' _ U h s).trans ?_
  refine (overPoint_apply D D' a U h (g.app U s)).trans ?_
  exact congrArg (fun t => a t) (readHom_apply D g U h s).symm

lemma realize_comp (a : N ⟶ N') (g : (linearStalk x).obj M ⟶ N) :
    D'.realize (g ≫ a) = D.realize g ≫ overPoint D D' a := by
  apply (skyscraperEquiv D' M).symm.injective
  change readHom D' _ = readHom D' _
  rw [readHom_realize, readHom_comp, readHom_realize]

lemma realize_precomp (f : M' ⟶ M) (g : (linearStalk x).obj M ⟶ N) :
    D.realize ((linearStalk x).map f ≫ g) = f ≫ D.realize g := by
  apply (skyscraperEquiv D M').symm.injective
  change readHom D _ = readHom D _
  rw [readHom_realize, readHom, CategoryTheory.Functor.map_comp, Category.assoc,
    ← readHom, readHom_realize]

lemma push_overPoint (p : X ⟶ Y) (a : N ⟶ N') :
    (Scheme.Modules.pushforward p).map (overPoint (skyModel x N) (skyModel x N') a) =
      overPoint (pushModel x N p) (pushModel x N' p)
        ((ModuleCat.restrictScalars (p.stalkMap x).hom).map a) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  apply ((pushModel x N' p).read U).injective
  funext h
  refine Eq.trans ?_ (overPoint_apply (pushModel x N p) (pushModel x N' p) _ U h.down s).symm
  exact overPoint_apply (skyModel x N) (skyModel x N') a (p ⁻¹ᵁ U) h.down s

end IsoComm.V23.Ringed
