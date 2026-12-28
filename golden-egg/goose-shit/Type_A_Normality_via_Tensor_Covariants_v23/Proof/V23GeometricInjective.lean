import Proof.V23GeometricLocalAffine
import Proof.V23McKayLocalExtension
import Proof.V23Tilde

/-!
# Restrictions and affine sections of injective sheaves

A local morphism into an injective sheaf extends globally by the
extension property with the empty family of vanishing conditions. For an open immersion,
pushforward of a monomorphism is monic, and restriction of that map is
canonically the given monomorphism. These two facts imply injectivity
on the open subscheme. The adjunction for tilde then gives an
injective module of sections on an affine open.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules Cech.Direct Cx IsoComm.V19.Hilb.Affine
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {X Y : Scheme.{0}}

namespace Local
variable {M I : Y.Modules} [Injective I]

theorem extend_open (a : X ⟶ Y) [IsOpenImmersion a] (f : M.restrict a ⟶ I.restrict a) :
    ∃ g : M ⟶ I, (restrictFunctor a).map g = f := by
  obtain ⟨q,rfl⟩ := onOpen_surjective a f
  obtain ⟨g,hg,_⟩ := extend_global (fun _ : Empty => ⊥) q (by intro i; exact i.elim)
  exact ⟨g,congrArg (onOpen a) hg⟩

end Local

theorem inj_restrict (a : X ⟶ Y) [IsOpenImmersion a] (I : Y.Modules) [Injective I] :
    Injective (I.restrict a) where
  factors := by
    intro M N g f hf
    let G := pushforward a
    let F := restrictFunctor a
    let e := restrictFunctorAdjCounitIso a
    have := (restrictAdjunction a).isRightAdjoint
    have : Mono (G.map f) := inferInstance
    obtain ⟨h,hh⟩ := Local.extend_open (M:=G.obj M) (I:=I) a (e.hom.app M ≫ g)
    refine ⟨e.inv.app N ≫ F.map (Injective.factorThru h (G.map f)),?_⟩
    have hn : f ≫ e.inv.app N = e.inv.app M ≫ F.map (G.map f) := e.inv.naturality f
    rw [← Category.assoc,hn,Category.assoc,← F.map_comp,Injective.comp_factorThru]
    exact (congrArg (e.inv.app M ≫ ·) hh).trans ((e.app M).inv_hom_id_assoc g)

theorem sec_injective {R : CommRingCat.{0}} (a : Spec R ⟶ Y) [IsOpenImmersion a]
    (I : Y.Modules) [Injective I] : Injective (Sec a I) :=
  tilde.adjunction.map_injective (I.restrict a) (inj_restrict a I)

end IsoComm.V19.Hilb.Geometric
