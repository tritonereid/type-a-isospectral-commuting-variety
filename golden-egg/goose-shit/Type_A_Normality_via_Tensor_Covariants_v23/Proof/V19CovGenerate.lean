import Proof.V19CovTable
import Proof.Interpolation

/-!
# Tensor generation from normality and Schur–Weyl

The independent polynomial proof of normality supplies a polynomial lift of
each entry. We lift before taking fixed vectors. Orthogonal splitting on the
finite source, followed by Schur–Weyl and the contraction rules, puts the
diagonal table in the span of decorated permutations.
-/
noncomputable section
namespace IsoComm.V19
open Chart.Row Coloring Diag Cov Equiv MvPolynomial Matrix Reynolds
variable {n m : ℕ}

local instance normAlg (n : ℕ) : Algebra ℂ (Norm n) := (Norm n).algebra'
local instance normMod (n : ℕ) : Module ℂ (Norm n) := Algebra.toModule

namespace FFT

lemma coord_induction {P : Coord n → Prop}
    (hx : ∀ i j, P (Xmat n i j)) (hy : ∀ i j, P (Ymat n i j))
    (ha : ∀ i, P (eigA i)) (hb : ∀ i, P (eigB i))
    (hc : ∀ c, P (algebraMap ℂ (Coord n) c))
    (add : ∀ x y, P x → P y → P (x+y)) (mul : ∀ x y, P x → P y → P (x*y))
    (x : Coord n) : P x := by
  obtain ⟨x,hx'⟩ := x
  change x ∈ Algebra.adjoin ℂ (generators n) at hx'
  induction hx' using Algebra.adjoin_induction with
  | mem x hx' =>
    rcases hx' with ⟨i,j,rfl⟩|⟨i,j,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
    · exact hx i j
    · exact hy i j
    · exact ha i
    · exact hb i
  | algebraMap c => exact hc c
  | add x y hx hy h k => exact add ⟨x,hx⟩ ⟨y,hy⟩ h k
  | mul x y hx hy h k => exact mul ⟨x,hx⟩ ⟨y,hy⟩ h k

abbrev tensorCover (n m : ℕ) := cover (act (rho n) m) (bound n m)

def Admissible (x : Norm n) : Prop :=
  ∀ (m : ℕ) (r s : Word n m), single r s x ∈ tensorCover n m

lemma admissible_one (n : ℕ) : Admissible (1 : Norm n) := by
  intro m r s
  refine mem_cover.mpr ⟨constants (rho n) _ bound_const,single r s (1 : ℂ),?_⟩
  change includeTensor (Norm n) (single r s 1) = _
  ext i j
  rw [includeTensor_apply,single_apply,single_apply]
  split_ifs <;> simp

lemma Admissible.add {x y : Norm n} (hx : Admissible x) (hy : Admissible y) :
    Admissible (x + y) := by
  intro m r s
  rw [Matrix.single_add]
  exact (tensorCover n m).add_mem (hx _ _ _) (hy _ _ _)

lemma Admissible.xy {x : Norm n} (hx : Admissible x) (b : Bool) (i j : Fin n) :
    Admissible (universal n b i j * x) := by
  intro m r s
  rw [← cap_single]
  exact cover_through (hx (m+1) _ _) (capLin (universal n b))
    (cap_inter (universal_equivariant n b)) (bound_cap b)

lemma Admissible.scale {x z : Norm n} (hx : Admissible x) (hz : ∀ g, rho n g z = z) :
    Admissible (z * x) := by
  intro m r s
  have e : FFT.scale z (single r s x) = single r s (z*x) := by
    refine Matrix.ext fun i j => ?_
    change z * single r s x i j = _
    rw [single_apply,single_apply,mul_ite,mul_zero]
  rw [← e]
  exact cover_through (hx _ _ _) (FFT.scale z) (scale_inter hz) (bound_scale z)

lemma admissible_coord (a : Coord n) :
    ∀ x : Norm n, Admissible x →
      Admissible (algebraMap (Coord n) (Norm n) a * x) := by
  apply coord_induction
    (P := fun a => ∀ x : Norm n, Admissible x →
      Admissible (algebraMap (Coord n) (Norm n) a * x)) _ _ _ _ _ _ _ a
  · intro i j x h; exact h.xy false i j
  · intro i j x h; exact h.xy true i j
  · intro i x h; exact h.scale (fun g => by rw [rho_base]; rfl)
  · intro i x h; exact h.scale (fun g => by rw [rho_base]; rfl)
  · intro c x h
    exact h.scale (fun g => by rw [rho_base,AlgEquiv.commutes])
  · intro a b ha hb x h
    rw [(algebraMap (Coord n) (Norm n)).map_add,add_mul]
    exact (ha x h).add (hb x h)
  · intro a b ha hb x h
    rw [(algebraMap (Coord n) (Norm n)).map_mul,mul_assoc]
    exact ha _ (hb x h)

lemma admissible_all (x : Norm n) : Admissible x := by
  have hn := Chart.normal_of_interpolation (n := n) (Chart.interpolation_all n n)
  obtain ⟨a,ha⟩ := (isIntegrallyClosed_iff (Rat n)).mp hn x.property
  have he : algebraMap (Coord n) (Norm n) a = x := Subtype.ext ha
  simpa only [mul_one,he] using admissible_coord a 1 (admissible_one n)

lemma covered (T : Tensor n m (Norm n)) : T ∈ tensorCover n m := by
  rw [Matrix.matrix_eq_sum_single T]
  exact (tensorCover n m).sum_mem fun r _ =>
    (tensorCover n m).sum_mem fun s _ => admissible_all _ _ _ _

lemma built_of_cov {F : Entries n m} (hF : F ∈ cov n m) : F ∈ built n m := by
  obtain ⟨T,rfl⟩ := mem_cov.mp hF
  rw [← table_diag]
  change T.val ∈ bound n m
  exact cover_fixed (covered T.val) ((fixed_iff (rho n) T.val).mpr T.property)

end FFT

/-- Full tensor generation for all ranks and tensor orders. -/
theorem cov_generated (n m : ℕ) : generated n m := by
  intro P gen add F hF
  exact FFT.built_induction gen add (FFT.built_of_cov hF)

theorem cov_induction {P : Entries n m → Prop} (gen : ∀ σ H, P (graph σ H))
    (add : ∀ F G, P F → P G → P (F + G)) {F : Entries n m} (hF : F ∈ cov n m) :
    P F := cov_generated n m gen add hF

theorem tensor_top (n m : ℕ) : Subsingleton (Top n m) := by
  apply (vanishing_iff (X_equivariant n) (Y_equivariant n) m).mpr
  intro T
  have h (F : Entries n (m+1)) (hF : F ∈ cov n (m+1)) :
      ∃ U ∈ pieces n (m+1), V19.diag n (m+1) U = F := by
    apply cov_induction (P := fun F =>
      ∃ U ∈ pieces n (m+1), V19.diag n (m+1) U = F) graph_lift' _ hF
    rintro _ _ ⟨U,hU,rfl⟩ ⟨V,hV,rfl⟩
    exact ⟨U+V,Submodule.add_mem _ hU hV,map_add _ _ _⟩
  obtain ⟨U,hU,he⟩ := h _ (mem_cov.mpr ⟨T,rfl⟩)
  obtain rfl := diag_injective _ _ he
  exact hU

end IsoComm.V19
