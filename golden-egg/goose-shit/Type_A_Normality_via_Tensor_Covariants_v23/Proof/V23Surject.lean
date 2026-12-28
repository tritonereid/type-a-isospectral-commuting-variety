import Proof.V23Single
import Proof.V19DepthProposition51
import Proof.V19CovGenerate

/-!
# Surjectivity in the last degree from the derived comparison

The argument uses the geometric upper bound before applying the comparison.
The independent proof of normality remains the foundation for the presentation
by coefficient tables.
-/

noncomputable section
namespace IsoComm.V23.Last
open V19 V19.Cx V19.Hilb V19.Hilb.Compare V19.Hyper Cov Coloring Tensors
open CategoryTheory CategoryTheory.Limits DerivedCategory
open scoped TensorProduct Classical
attribute [local instance] HasDerivedCategory.standard V19.normAlg V19.normMod Tensors.normGroup Tensors.normMonoid
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 60000
variable {n m : ℕ}

lemma fiber_bound (p : PrimeSpectrum (R n m)) (hm : 0 < m) :
    (PrimeStratum p.asIdeal).pfiber < m := by
  let k : Fin m := ⟨0,hm⟩
  let s := PrimeStratum p.asIdeal
  have h : 0 < s.ps.card := Finset.card_pos.mpr ⟨s.p k,(s.mem_ps _).mpr ⟨k,rfl⟩⟩
  exact Nat.sub_lt hm h

theorem geometric_vanishing (n m : ℕ) (hm : 0 < m) :
    IsZero (Hyper.H (T n m) m) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply (Module.support_eq_empty_iff (R := R n m)).mp
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  exact (fiber_bound p hm).not_ge (Edge.twist_geometry m hm p hp).2

theorem surj_of_isZero {A : Type} [CommRing A] (X : Cube A (m+1))
    (h : IsZero (Hyper.H X.complex (m+1))) : Function.Surjective (X.d m) := by
  have hex : X.complex.ExactAt (m+1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr (h.of_iso (homologyIso _ _).symm)
  rw [HomologicalComplex.exactAt_iff' _ m (m+1) (m+1+1) (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hex
  change Function.Exact (X.complex.d m (m+1)).hom (X.complex.d (m+1) (m+1+1)).hom at hex
  erw [V19.Edge.cube_d X m,V19.Edge.cube_d X (m+1)] at hex
  intro x
  have : Subsingleton ↥(X.complex.X (m+1+1)) := subsingleton_above X (m+1+1) (by omega)
  exact (hex x).mp (Subsingleton.elim _ _)

theorem surjective_of_comparison (e : image (C n (m+1)) ≅ image (T n (m+1))) :
    Function.Surjective ((covCube n (m+1)).d m) :=
  surj_of_isZero _ ((geometric_vanishing n (m+1) (by omega)).of_iso
    ((homologyFunctor _ ((m+1 : ℕ) : ℤ)).mapIso e))

theorem last_surjective (n m : ℕ) :
    Function.Surjective ((covCube n (m+1)).d m) :=
  surjective_of_comparison (Hilb.Compare.iso n (m+1))

theorem last_global (n m : ℕ) (f : TensorHom n (m+1)) :
    ∃ x : term n (m+1) m, globalTop n (m+1) ((covCube n (m+1)).d m x) = f := by
  obtain ⟨x,hx⟩ := last_surjective n m ((globalTop n (m+1)).symm f)
  exact ⟨x,by rw [hx,LinearEquiv.apply_symm_apply]⟩

end IsoComm.V23.Last
