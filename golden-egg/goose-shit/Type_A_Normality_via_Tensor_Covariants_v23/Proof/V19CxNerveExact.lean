import Proof.V19CxNerveContract
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Exactness on the diagram category by evaluation at the intersections
-/

noncomputable section
namespace IsoComm.V19.Cech.Nerve
open Cx CategoryTheory CategoryTheory.Limits
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000
variable {t d : ℕ} {R : Type} [CommRing R]


lemma seq_exact (Y : ShortComplex (Diagram R t))
    (h : ∀ S, (Y.map ((evaluation _ _).obj S)).Exact) : Y.Exact := by
  simp only [ShortComplex.exact_iff_isZero_homology] at h ⊢
  rw [IsZero.iff_id_eq_zero]
  apply NatTrans.ext
  funext S
  exact (IsZero.of_iso (h S) (Y.mapHomologyIso ((evaluation _ _).obj S)).symm).eq_of_src _ _

lemma exact_boundaries (R : Type) [CommRing R] (t d : ℕ) :
    (ShortComplex.mk _ _ (boundary_boundary R t d)).Exact := by
  apply seq_exact
  intro S
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
  intro x
  constructor
  · intro hx
    change bd R S d x = 0 at hx
    obtain ⟨j,hj⟩ := S.property
    have he := contract (d:=d) (S:=S) (R:=R) x j hj
    rw [hx,map_zero,zero_add] at he
    exact ⟨_,he⟩
  · rintro ⟨y,rfl⟩
    have he := congrArg (fun f => (f : free R t (d+1+1) ⟶ free R t d).app S y)
      (boundary_boundary R t d)
    exact he

lemma boundary_surjective (R : Type) [CommRing R] (S : Open t) :
    Function.Surjective (bd R S 0) := by
  obtain ⟨j,hj⟩ := S.property
  have he : (bd R S 0).comp (cone R S 0 j) = LinearMap.id := by
    apply gen_ext
    intro D
    have hD : D.val.val = ∅ := Finset.card_eq_zero.mp D.val.property
    rw [LinearMap.comp_apply,LinearMap.id_apply,cone_gen,← simple_gen D,hD,
      ite_eq_right (Finset.notMem_empty _)]
    simp only [sign,Finset.filter_empty,Finset.card_empty,pow_zero,one_smul,
      Finset.insert_empty]
    rw [bd_simple (Finset.card_singleton j) (Finset.singleton_subset_iff.mpr hj)]
    have he : sign R {j} j = 1 := (sign_self R ∅ j).trans (by simp [sign])
    simp [he]
  intro x
  exact ⟨_,DFunLike.congr_fun he x⟩

instance (R : Type) [CommRing R] (t : ℕ) : Epi (boundary R t 0) := by
  apply (NatTrans.epi_iff_epi_app _).mpr
  exact fun S => (ModuleCat.epi_iff_surjective _).mpr (boundary_surjective R S)

end IsoComm.V19.Cech.Nerve

