import Proof.V19CovQuotAction
import Proof.V19CovCycleScheme
import Proof.V19DepthModOpen

/-!
# Sections on affine charts and their pullbacks

The chart identifications use the rings of sections of the structure
sheaf itself. Naturality identifies the induced morphisms from the
algebra homomorphisms of charts.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Procesi
open AlgebraicGeometry CategoryTheory
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000
variable {X Y : Scheme.{0}} {R S : CommRingCat.{0}}

def sections (f : Spec R ⟶ X) [IsOpenImmersion f]
    (U : X.Opens) (e : U = f ''ᵁ ⊤) : Γ(X, U) ≅ R :=
  X.presheaf.mapIso (eqToIso e.symm).op ≪≫ f.appIso ⊤ ≪≫ Scheme.ΓSpecIso _

lemma contained (f : Spec R ⟶ X) [IsOpenImmersion f]
    {U : X.Opens} (e : U = f ''ᵁ ⊤) : ⊤ ≤ f ⁻¹ᵁ U := by
  rw [e,Scheme.Hom.preimage_image_eq]

lemma sections_hom (f : Spec R ⟶ X) [IsOpenImmersion f]
    (U : X.Opens) (e : U = f ''ᵁ ⊤) :
    (sections f U e).hom = f.appLE U ⊤ (contained f e) ≫ (Scheme.ΓSpecIso _).hom := by
  subst U
  simp only [sections,Iso.trans_hom,Scheme.Hom.appIso_hom']
  simp

lemma congr_appLE {f g : X ⟶ Y} (e : f = g) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) (h' : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V h = g.appLE U V h' := by subst g; rfl

set_option backward.isDefEq.respectTransparency false in
lemma sections_natural {f : Spec S ⟶ X} [IsOpenImmersion f]
    {g : Spec R ⟶ Y} [IsOpenImmersion g]
    {U : X.Opens} {V : Y.Opens} (e : U = f ''ᵁ ⊤) (e' : V = g ''ᵁ ⊤)
    (i : X ⟶ Y) (F : R ⟶ S) (c : f ≫ i = Spec.map F ≫ g)
    (h : U ≤ i ⁻¹ᵁ V) :
    i.appLE V U h ≫ (sections f U e).hom =
      (sections g V e').hom ≫ F := by
  rw [sections_hom,sections_hom,Category.assoc,← Scheme.ΓSpecIso_naturality,
    ← Category.assoc,← Category.assoc,Scheme.Hom.appLE_comp_appLE]
  congr 1
  rw [Scheme.Hom.appTop,Scheme.Hom.app_eq_appLE,Scheme.Hom.appLE_comp_appLE]
  exact congr_appLE c V ⊤ _ _

end IsoComm.V19.Hilb.Procesi
