import Proof.V19CxNerveProjective
import Proof.V19CxNerveUnit

/-!
# The limit of a diagram is represented by the constant rank one module
-/

noncomputable section
namespace IsoComm.V19.Cech.Nerve
open Cx CategoryTheory CategoryTheory.Limits
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000
variable {t d : ℕ} {R : Type} [CommRing R]


abbrev sections (R : Type) [CommRing R] (t : ℕ) :
    Diagram R t ⥤ ModuleCat.{0} R :=
  (linearCoyoneda R (Diagram R t)).obj (Opposite.op (const R t))

variable (F : Diagram R t)

def evaluate (S : Open t) : (sections R t).obj F ⟶ F.obj S :=
  ModuleCat.ofHom {
    toFun f := f.app S (1:R)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

def sectionCone : Cone F where
  pt := (sections R t).obj F
  π :=
    { app := evaluate F
      naturality := by
        intro S T e
        ext f
        change f.app T (1:R) = (f.app S ≫ F.map e) (1:R)
        rw [← f.naturality]
        rfl }

def assemble (s : Cone F) (x : s.pt) : const R t ⟶ F where
  app S := ModuleCat.ofHom {
    toFun r := (r : R) • s.π.app S x
    map_add' r u := add_smul _ _ _
    map_smul' a r := mul_smul a r _
  }
  naturality S T e := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change R at r
    change (r : R) • s.π.app T x = F.map e ((r : R) • s.π.app S x)
    rw [map_smul,← ModuleCat.comp_apply,s.w]

def glue (s : Cone F) : s.pt ⟶ (sections R t).obj F :=
  ModuleCat.ofHom {
    toFun := assemble F s
    map_add' := by
      intro x y
      apply NatTrans.ext
      funext S
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change R at r
      change (r:R) • s.π.app S (x+y) = r • s.π.app S x + r • s.π.app S y
      rw [map_add,smul_add]
    map_smul' := by
      intro c x
      apply NatTrans.ext
      funext S
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change R at r
      change (r:R) • s.π.app S (c • x) = c • (r • s.π.app S x)
      rw [map_smul,smul_comm]
  }

def limiting : IsLimit (sectionCone F) where
  lift := glue F
  fac s S := by
    ext x
    change (1:R) • s.π.app S x = _
    exact one_smul R _
  uniq s f h := by
    ext x
    apply NatTrans.ext
    funext S
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change R at r
    have he : (f x).app S (1:R) = s.π.app S x := congrArg (fun z => z x) (h S)
    change (f x).app S r = (r:R) • s.π.app S x
    erw [← he,← map_smul]
    change (f x).app S r = (f x).app S ((r:R)*1)
    exact congrArg (fun q : R => (f x).app S q) (mul_one r).symm

def sectionsIso : (sections R t).obj F ≅ limit F :=
  (limiting F).conePointUniqueUpToIso (limit.isLimit F)


lemma sectionsIso_hom_π (S : Open t) :
    (sectionsIso F).hom ≫ limit.π F S = evaluate F S :=
  (limiting F).conePointUniqueUpToIso_hom_comp (limit.isLimit F) S

def representation (R : Type) [CommRing R] (t : ℕ) : sections R t ≅ lim :=
  NatIso.ofComponents (fun F => sectionsIso F) (by
    intro F G f
    apply limit.hom_ext
    intro S
    rw [Category.assoc,Category.assoc,limit.map_π,sectionsIso_hom_π,
      ← Category.assoc,sectionsIso_hom_π]
    rfl)

end IsoComm.V19.Cech.Nerve

