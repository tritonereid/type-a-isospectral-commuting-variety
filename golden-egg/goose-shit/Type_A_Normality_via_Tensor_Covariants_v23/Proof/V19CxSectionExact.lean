import Proof.V19CxSectionCube
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Left exactness of families of sections. -/

noncomputable section

namespace IsoComm.V19.Cech.Direct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

variable {X : Scheme.{0}} {t d : ℕ}

variable {R : Type} [CommRing R] {W U : X.Opens} {S : ShortComplex X.Modules}
  {M N : X.Modules} (a : R →+* Γ(X, W)) (V : Fin t → X.Opens)

def atOpen (U : X.Opens) : X.Modules ⥤ ModuleCat Γ(X, U) :=
  SheafOfModules.evaluation X.ringCatSheaf (op U)

instance (U : X.Opens) : PreservesFiniteLimits (atOpen U) := by
  exact SheafOfModules.Finite.evaluationPreservesFiniteLimits X.ringCatSheaf (op U)

lemma exact_app (h : S.ShortExact) (U : X.Opens) :
    Function.Exact (S.f.app U) (S.g.app U) := by
  have e := h.exact.map_of_mono_of_preservesKernel (atOpen U) h.mono_f inferInstance
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp e

lemma mono_app (φ : M ⟶ N) [Mono φ] (U : X.Opens) : Function.Injective (φ.app U) :=
  (ModuleCat.mono_iff_injective ((atOpen U).map φ)).mp inferInstance

lemma exact_cell (h : S.ShortExact) (d : ℕ) :
    Function.Exact ((toCube a V S.f).degree d) ((toCube a V S.g).degree d) := by
  intro x
  constructor
  · intro hx
    have e (D : Cx.Cell t d) : ∃ y : (cube a V S.X₁).obj D.val,
        (toCube a V S.f).app D.val y = x D :=
      (exact_app h _ (x D)).mp (congrFun hx D)
    choose y hy using e
    exact ⟨y,funext hy⟩
  rintro ⟨y,rfl⟩
  exact funext fun D => (exact_app h _ _).mpr ⟨y D,rfl⟩

lemma mono_cell (φ : M ⟶ N) [Mono φ] (d : ℕ) : Function.Injective ((toCube a V φ).degree d) :=
  fun _ _ h => funext fun D => mono_app φ _ (congrFun h D)

end IsoComm.V19.Cech.Direct

