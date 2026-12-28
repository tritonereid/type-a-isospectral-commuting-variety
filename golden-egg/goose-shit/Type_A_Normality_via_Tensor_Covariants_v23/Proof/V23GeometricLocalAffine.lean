import Proof.V23GeometricLocalOpen
import Proof.V23GeometricPull

/-!
# Local morphisms on affine opens

For a quasi-coherent source and arbitrary target, the local morphisms
on an affine open are precisely linear maps of their section modules.
The correspondence respects composition on the target.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric.Local
open AlgebraicGeometry CategoryTheory
open Scheme.Modules Cech.Direct IsoComm.V19.Hilb.Affine IsoComm.V19.Hilb.Affine.Descent
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

variable {X : Scheme.{0}} {R : CommRingCat.{0}} {T M N : X.Modules}

lemma top_surjective {A B : (Spec R).Modules} [A.IsQuasicoherent]
    (u : sect A →ₗ[R] sect B) :
    ∃ g : A ⟶ B, (moduleSpecΓFunctor.map g).hom = u := by
  let r := ModuleCat.ofHom (R:=↥R) (X:=↥(sect A)) (Y:=↥(sect B)) u
  let k := (tilde.adjunction.homEquiv (sect A) B).symm r
  let g := inv A.fromTildeΓ ≫ k
  have e : A.fromTildeΓ ≫ g = k := IsIso.hom_inv_id_assoc _ _
  refine ⟨g,LinearMap.ext fun x => ?_⟩
  have h := congrArg (fun f : tilde (sect A) ⟶ B => f.app ⊤ (gen (sect A) x)) e
  dsimp only at h
  erw [Hom.comp_app,ConcreteCategory.comp_apply,fromTilde_gen A x] at h
  refine h.trans ?_
  have h' := (tilde.adjunction.homEquiv (sect A) B).apply_symm_apply r
  rw [Adjunction.homEquiv_unit] at h'
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h') x

variable [T.IsQuasicoherent] (a : Spec R ⟶ X) [IsOpenImmersion a] {U : X.Opens}

def readTop : Local T M (a ''ᵁ ⊤) ≃+ (Sec a T →ₗ[R] Sec a M) := by
  let l : Local T M (a ''ᵁ ⊤) →+ (Sec a T →ₗ[R] Sec a M) := {
    toFun f := (moduleSpecΓFunctor.map (onOpen a f)).hom
    map_zero' := rfl
    map_add' _ _ := rfl }
  refine AddEquiv.ofBijective l ⟨?_,?_⟩
  · intro f g e
    apply onOpen_injective a
    exact affine_ext fun x => DFunLike.congr_fun e x
  · intro u
    obtain ⟨g,hg⟩ := top_surjective (A:=T.restrict a) (B:=M.restrict a) u
    obtain ⟨f,rfl⟩ := onOpen_surjective a g
    exact ⟨f,hg⟩

def read (h : U = a ''ᵁ ⊤) : Local T M U ≃+ (Sec a T →ₗ[R] Sec a M) := by
  subst U
  exact readTop a

theorem read_apply (h : U = a ''ᵁ ⊤) (f : Local T M U) (x : Sec a T) :
    read a h f x = app f h.ge x := by
  subst U
  rfl

lemma read_post (h : U = a ''ᵁ ⊤) (g : M ⟶ N) (f : Local T M U) :
    read a h (post g f) = (sectionsMap g a).comp (read a h f) := by
  subst U
  rfl

end IsoComm.V19.Hilb.Geometric.Local
