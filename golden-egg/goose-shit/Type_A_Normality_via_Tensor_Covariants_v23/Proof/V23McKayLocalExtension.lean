import Proof.V23GeometricLocal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule

/-!
# Extension of local morphisms into an injective sheaf

A map prescribed on one open and required to vanish on a family of
other opens defines a map on a subpresheaf. On an open contained in
one of the prescribed opens this subpresheaf is all of T, and on
every other open it is zero. Injectivity extends it to a global map.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric.Local
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules Cech.Direct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000

variable {X : Scheme.{0}} {ι : Type} (T : X.Modules) (V : X.Opens) (U : ι → X.Opens)

def cut : PresheafOfModules.Submodule T.val where
  obj L :=
    { carrier := {x | x = 0 ∨ L.unop ≤ V ∨ ∃ i, L.unop ≤ U i}
      zero_mem' := Or.inl rfl
      add_mem' := by
        rintro x y (rfl|h) (rfl|h') <;> first | exact Or.inr h | exact Or.inr h' | simp
      smul_mem' := by
        rintro a x (rfl|h)
        · exact Or.inl (smul_zero _)
        · exact Or.inr h }
  map {L K} e := by
    intro x hx
    change T.val.map e x = 0 ∨ K.unop ≤ V ∨ ∃ i, K.unop ≤ U i
    rcases hx with rfl|h|⟨i,h⟩
    · exact Or.inl (map_zero (T.val.map e).hom)
    · exact Or.inr (Or.inl ((leOfHom e.unop).trans h))
    · exact Or.inr (Or.inr ⟨i,(leOfHom e.unop).trans h⟩)

variable {T V} {M : X.Modules} (f : Local T M V)
  (hf : ∀ i (L : X.Opens) (p : L ≤ V), L ≤ U i → ∀ x : Γ(T,L), f.app p x = 0)

def onCut (L : X.Opens) : Γ(T,L) →ₗ[Γ(X,L)] Γ(M,L) :=
  if p : L ≤ V then f.app p else 0

include hf in
lemma onCut_natural {L K : X.Opens} (h : K ≤ L) (x : Γ(T,L))
    (hx : x = 0 ∨ L ≤ V ∨ ∃ i, L ≤ U i) :
    onCut f K (raw T h x) = raw M h (onCut f L x) := by
  by_cases hl : L ≤ V
  · unfold onCut
    rw [dite_eq_left (h.trans hl),dite_eq_left hl]
    exact f.property hl h x
  rcases hx with rfl|h'|⟨i,hi⟩
  · rw [map_zero (raw T h).hom,map_zero,map_zero,map_zero (raw M h).hom]
  · exact (hl h').elim
  · unfold onCut
    rw [dite_eq_right hl,LinearMap.zero_apply,map_zero (raw M h).hom]
    split
    · exact hf i K _ (h.trans hi) _
    · rfl

def cutMap (hf : ∀ i (L : X.Opens) (p : L ≤ V), L ≤ U i → ∀ x : Γ(T,L), f.app p x = 0) :
    (cut T V U).toPresheafOfModules ⟶ M.val where
  app L := ModuleCat.ofHom ((onCut f L.unop).comp ((cut T V U).obj L).subtype)
  naturality {L K} e := by
    ext x
    exact onCut_natural U f hf (leOfHom e.unop) x.val x.property

include hf in
theorem extend_global [hM : Injective M] :
    ∃ g : T ⟶ M, global g V = f ∧ ∀ i, global g (U i) = 0 := by
  let : Injective M.val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).map_injective M hM
  obtain ⟨g,hg⟩ := Injective.factors (cutMap U f hf) (cut T V U).ι
  have he (L : X.Opens) (x : Γ(T,L)) (hx : L ≤ V ∨ ∃ i, L ≤ U i) :
      g.app (op L) x = onCut f L x :=
    congrArg (fun k => (k.app (op L)) (⟨x,Or.inr hx⟩ : (cut T V U).obj (op L))) hg
  refine ⟨⟨g⟩,?_,?_⟩
  · apply ext
    intro L hL x
    exact (he L x (Or.inl hL)).trans (by unfold onCut; rw [dite_eq_left hL])
  · intro i
    apply ext
    intro L hL x
    refine (he L x (Or.inr ⟨i,hL⟩)).trans ?_
    unfold onCut
    split
    · exact hf i L _ hL _
    · rfl

end IsoComm.V19.Hilb.Geometric.Local
