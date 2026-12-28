import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.StdBasis

/-!
# Koszul complex of commuting operators

Write the exterior factor using alternating maps on the dual of a finite
coordinate space. This makes contraction insertion of one argument, with
the commuting operators acting on the coefficients.
-/

noncomputable section
namespace IsoComm.V23.Koszul
open AlternatingMap

variable (D ι M : Type) [CommRing D] [AddCommGroup M] [Module D M]

abbrev Form (q : ℕ) := (ι → D) [⋀^Fin q]→ₗ[D] M

variable {D ι M} {q : ℕ}

def ev (v : Fin q → ι → D) : Form D ι M q →ₗ[D] M where
  toFun z := z v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma eval_sum {α : Type} [Fintype α] (z : α → Form D ι M q) (v : Fin q → ι → D) :
    (∑ i, z i) v = ∑ i, z i v :=
  map_sum (ev v) _ _

def post (q : ℕ) (u : Module.End D M) : Module.End D (Form D ι M q) where
  toFun z := u.compAlternatingMap z
  map_add' z w := AlternatingMap.ext fun v => map_add u (z v) (w v)
  map_smul' c z := AlternatingMap.ext fun v => map_smul u c (z v)

@[simp] lemma post_apply (u : Module.End D M) (z : Form D ι M q) (v : Fin q → ι → D) :
    post q u z v = u (z v) := rfl

lemma interchange (z : Form D ι M (q+2)) (x y : ι → D) :
    (z.curryLeft x).curryLeft y + (z.curryLeft y).curryLeft x = 0 := by
  have h := z.curryLeft_same (n := q) (x+y)
  simpa only [map_add, curryLeft_add, LinearMap.add_apply, curryLeft_same,
    zero_add, add_zero, add_comm] using h

variable [Fintype ι] [DecidableEq ι] (δ : ι → Module.End D M)

abbrev unit (D : Type) [CommRing D] (i : ι) : ι → D := Pi.single i 1

/-- Differential from degree `q+1` to degree `q`. -/
def diff (q : ℕ) : Form D ι M (q+1) →ₗ[D] Form D ι M q where
  toFun z := ∑ i, (δ i).compAlternatingMap (z.curryLeft (unit D i))
  map_add' z w := by
    apply AlternatingMap.ext
    intro v
    simp only [add_apply, eval_sum, LinearMap.compAlternatingMap_apply,
      curryLeft_apply_apply, map_add, Finset.sum_add_distrib]
  map_smul' c z := by
    apply AlternatingMap.ext
    intro v
    simp only [RingHom.id_apply, smul_apply, eval_sum,
      LinearMap.compAlternatingMap_apply, curryLeft_apply_apply, map_smul, Finset.smul_sum]

lemma diff_apply (z : Form D ι M (q+1)) (v : Fin q → ι → D) :
    diff δ q z v = ∑ i, δ i (z (Matrix.vecCons (unit D i) v)) :=
  eval_sum (fun i => (δ i).compAlternatingMap (z.curryLeft (unit D i))) v

lemma diff_post (u : Module.End D M) (hu : ∀ i, Commute u (δ i))
    (z : Form D ι M (q+1)) :
    diff δ q (post (q+1) u z) = post q u (diff δ q z) := by
  apply AlternatingMap.ext
  intro v
  rw [diff_apply, post_apply, diff_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (hu i).eq.symm _

theorem diff_diff (hδ : ∀ i j, Commute (δ i) (δ j)) (q : ℕ) (z : Form D ι M (q+2)) :
    diff δ q (diff δ (q+1) z) = 0 := by
  apply AlternatingMap.ext
  intro v
  simp only [diff_apply, map_sum, zero_apply]
  let f (ij : ι × ι) :=
    δ ij.1 (δ ij.2 (((z.curryLeft (unit D ij.2)).curryLeft (unit D ij.1)) v))
  refine (Fintype.sum_prod_type f).symm.trans ?_
  refine Finset.sum_involution (fun ij _ => ij.swap) ?_ ?_ (fun _ _ => Finset.mem_univ _)
    (fun _ _ => rfl)
  · rintro ⟨i,j⟩ _
    have h := congrArg (fun a : Form D ι M q => a v)
      (interchange z (unit D j) (unit D i))
    have hc (m : M) : δ j (δ i m) = δ i (δ j m) := DFunLike.congr_fun (hδ j i).eq m
    dsimp only [f, Prod.swap]
    rw [hc, ← map_add, ← map_add, show
      (z.curryLeft (unit D j)).curryLeft (unit D i) v +
      (z.curryLeft (unit D i)).curryLeft (unit D j) v = 0 from h, _root_.map_zero, _root_.map_zero]
  · rintro ⟨i,j⟩ _ h e
    have he : j = i := congrArg Prod.fst e
    subst j
    apply h
    simp only [f, curryLeft_same, zero_apply, _root_.map_zero]

end IsoComm.V23.Koszul
