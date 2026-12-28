import Proof.V19CovSmoothTangent
import Proof.V19DepthProcesi

/-!
# The normalized tautological frame on the unordered chart

Interpolation is insensitive to permutations of the evaluation rows.
Consequently its coefficients, including both multiplication matrices,
lie in the invariant ring.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Smooth
open Cx Coloring Matrix Interpolation
open scoped Classical
variable {n m : ℕ} {S : Finset (Fin (count n m))}

abbrev A (S : Finset (Fin (count n m))) := ↥(base n m S)

lemma scalar_mem (S : Finset (Fin (count n m))) (c : ℂ) :
    algebraMap ℂ (K n m) c ∈ base n m S :=
  ⟨poly_mem S (MvPolynomial.C c),fun σ => by
      change perm n σ (embed n m (MvPolynomial.C c)) = _
      rw [perm_embed]; exact congrArg (embed n m) ((qPoly σ).commutes c)⟩

scoped instance complex (S : Finset (Fin (count n m))) : Algebra ℂ (base n m S) :=
  ((algebraMap ℂ (K n m)).codRestrict (base n m S) (scalar_mem S)).toAlgebra

scoped instance complex_tower (S : Finset (Fin (count n m))) :
    IsScalarTower ℂ (base n m S) (K n m) := .of_algebraMap_eq fun _ => rfl

scoped instance toChart (S : Finset (Fin (count n m))) :
    IsScalarTower ℂ (base n m S) (U S) := .of_algebraMap_eq fun _ => rfl

def act (σ : Orderings m) (S : Finset (Fin (count n m))) : U S →+* U S :=
  ((perm n σ).toRingHom.comp (ordered n m S).val.toRingHom).codRestrict _ fun x =>
    perm_mem x.property σ

lemma act_value (σ : Orderings m) (S : Finset (Fin (count n m))) (p q : ℕ) (k : Fin m) :
    act σ S (values S p q k) = values S p q (σ k) := by
  apply Subtype.ext
  change perm n σ (embed n m (px n k) ^ p * embed n m (py n k) ^ q) = _
  rw [map_mul,map_pow,map_pow,perm_embed,perm_embed,q_px,q_py]
  rfl

variable (a : ↥S)

set_option synthInstance.maxHeartbeats 100000 in
theorem fixed_coeff (p q : ℕ) (j : Fin m) : fixed (coeff a p q j).val := by
  intro σ
  have h : (act σ S ∘ coeff a p q) = coeff a p q := by
    apply Interpolation.injective a
    rw [eval_coeff]
    funext k
    obtain ⟨l,rfl⟩ := σ.surjective k
    have h := congrArg (act σ S) (sum_coeff a p q l)
    simp only [map_sum,map_mul,mat_apply,act_value] at h
    simpa only [mulVec,dotProduct,mat_apply,Function.comp_apply] using h
  exact congrArg Subtype.val (congrFun h j)

def col (p q : ℕ) (j : Fin m) : A S := ⟨_,(coeff a p q j).property,fixed_coeff a p q j⟩

def mult (p q : ℕ) : Mat (A S) m :=
  Matrix.of fun i j => col a (p + (box a j).1.val) (q + (box a j).2.val) i

lemma base_inj (S : Finset (Fin (count n m))) : Function.Injective (includeBase S) :=
  fun _ _ h => Subtype.ext (congrArg (fun v : U S => v.val) h)

lemma mult_col (p q r t : ℕ) :
    mult a p q *ᵥ col a r t = col a (p+r) (q+t) := by
  funext i
  apply base_inj S
  rw [RingHom.map_mulVec]
  exact congrFun (Strict.values_mul a p q r t) i

lemma col_box (j : Fin m) :
    col a (box a j).1.val (box a j).2.val = Pi.single j 1 := by
  funext i
  apply base_inj S
  change coeff a (box a j).1.val (box a j).2.val i = includeBase S _
  rw [Strict.coeff_box]
  by_cases h : i = j <;> simp [h]

lemma mult_comm : mult a 1 0 * mult a 0 1 = mult a 0 1 * mult a 1 0 := by
  ext i j : 1
  have h : (mult a 1 0 * mult a 0 1) *ᵥ Pi.single j 1 =
      (mult a 0 1 * mult a 1 0) *ᵥ Pi.single j 1 := by
    rw [← col_box a j,← mulVec_mulVec,← mulVec_mulVec,mult_col,mult_col,mult_col,mult_col]
    simp
  rw [mulVec_single_one,mulVec_single_one] at h
  exact congrFun h i

def sx (S : Finset (Fin (count n m))) (i : Fin n) : A S :=
  ⟨_,poly_mem S (zx m i),fun _ => by rw [perm_embed,q_zx]⟩

def sy (S : Finset (Fin (count n m))) (i : Fin n) : A S :=
  ⟨_,poly_mem S (zy m i),fun _ => by rw [perm_embed,q_zy]⟩

def rat (b : Box m) : A S :=
  ⟨_,ratio_mem b a.property,ratio_fixed b _⟩

lemma rat_det (b : Box m) :
    rat a b = (Matrix.of fun i j => col a (b j).1.val (b j).2.val i).det := by
  apply base_inj S
  rw [RingHom.map_det]
  exact (Strict.column_det a b).symm

lemma rat_mul (j : ↥S) (b : Box m) : rat a (box j) * rat j b = rat a b := by
  apply base_inj S
  rw [map_mul]
  exact Strict.ratio_mul a j b

lemma rat_self : rat a (box a) = 1 := by
  apply base_inj S
  rw [map_one]
  exact Strict.ratio_self a

end IsoComm.V19.Hilb.Smooth
