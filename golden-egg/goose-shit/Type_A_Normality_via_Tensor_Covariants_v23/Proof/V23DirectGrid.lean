import Proof.V23DirectEdge
import Proof.V19CxAffineShift

/-!
# The Čech double complex of a resolution

The horizontal grading counts nonempty intersections, with singleton
intersections in degree zero. The vertical differential in column i is
the differential of the resolution multiplied by the i-th power of -1.
-/

noncomputable section
namespace IsoComm.V19.Cech.Direct
open AlgebraicGeometry CategoryTheory Cx
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 70000

variable {X : Scheme.{0}} {R : Type} [CommRing R] {W : X.Opens} {t : ℕ}
  (a : R →+* Γ(X, W)) (U : Fin t → X.Opens)
  {M N P : X.Modules}

lemma act_comp (f : M ⟶ N) (g : N ⟶ P) (i : ℕ) (x : (cube a U M).Term i) :
    (toCube a U g).degree i ((toCube a U f).degree i x) =
      (toCube a U (f ≫ g)).degree i x := rfl

lemma act_zero (i : ℕ) (x : (cube a U M).Term i) :
    (toCube a U (0 : M ⟶ N)).degree i x = 0 := rfl

variable (I : InjectiveResolution M)

def grid : Grid R where
  X i j := ModuleCat.of R ((cube a U (I.cocomplex.X j)).Term (i+1))
  h i j := (cube a U (I.cocomplex.X j)).d (i+1)
  v i j := (-1 : R)^i • (toCube a U (I.cocomplex.d j (j+1))).degree (i+1)
  hh i j := (cube a U (I.cocomplex.X j)).d_d (i+1)
  vv i j x := by
    simp only [LinearMap.smul_apply,map_smul,act_comp,HomologicalComplex.d_comp_d,act_zero,
      smul_zero]
  hv i j x := by
    simp only [LinearMap.smul_apply,map_smul,Cube.Hom.comm,pow_succ,mul_neg,mul_one,
      neg_smul,add_neg_cancel]

lemma horizontal_exact : (grid a U I).RowExact :=
  fun i j x hx => flasque_exact a U (injective_flasque (I.cocomplex.X j)) (i+1) x hx

lemma sign_twice (i : ℕ) {A : Type} [AddCommGroup A] [Module R A] (x : A) :
    (-1:R)^i • ((-1:R)^i • x) = x := by
  rw [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

variable (hf : ∀ D : Finset (Fin t), D.Nonempty → IsAffineOpen (face W U D))

include hf in
lemma vertical_exact [M.IsQuasicoherent] : (grid a U I).swap.RowExact := by
  intro j i (x : (cube a U (I.cocomplex.X (j+1))).Term (i+1)) hx
  let T := fun j => (cube a U (I.cocomplex.X j)).Term (i+1)
  let d := fun j => (toCube a U (I.cocomplex.d j (j+1))).degree (i+1)
  change (-1:R)^i • d (j+1) x = 0 at hx
  have h : d (j+1) x = 0 := by
    rw [← sign_twice (R:=R) i (d (j+1) x),hx,smul_zero]
  have hx' (D : Cell t (i+1)) : ∃ z : (cube a U (I.cocomplex.X j)).obj D.val,
      (toCube a U (I.cocomplex.d j (j+1))).app D.val z = x D :=
    (exact_affine I _ (hf D.val (Finset.card_pos.mp (by rw [D.property]; omega))) j (x D)).mp
      (congrFun h D)
  choose z hz using hx'
  have hz' : d j z = x := funext hz
  refine ⟨(-1:R)^i • (z : T j),?_⟩
  change (-1:R)^i • d j ((-1:R)^i • z) = x
  rw [map_smul,hz',sign_twice]

end IsoComm.V19.Cech.Direct
