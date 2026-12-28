import Proof.V19CxNumerator
import Proof.V19CxClear
import Proof.V19DepthOrbit

/-!
# The alternating coefficient of a rational operator
-/

noncomputable section
namespace IsoComm.V19.Hilb.Incidence
open Cx
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {i : Fin n}

open Interpolation

/-- Extract the coefficient of the sign representation. -/
def alt (n m : ℕ) : Op n m →ₗ[K n m] K n m where
  toFun F := ∑ σ, F σ * (Equiv.Perm.sign σ : ℤ)
  map_add' F G := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' u F := by simp [Finset.mul_sum,mul_assoc]

lemma alt_eval (F : Op n m) (b : Box m) :
    alt n m F * embed n m (delta n b) = applyOp F (embed n m (delta n b)) := by
  change (∑ σ, F σ * (Equiv.Perm.sign σ : ℤ)) * _ = _
  simp only [applyOp,perm_embed,delta_perm,map_mul,map_intCast,Finset.sum_mul,mul_assoc]

lemma alt_regular {F : Op n m} (hF : F ∈ operators S ∅) (a : ↥S) :
    alt n m F * embed n m (delta n (box a)) ∈ ordered n m S := by
  rw [alt_eval]
  exact reg_section (mem_ops.mp hF _)

lemma alt_num {F : Op n m} (hF : F ∈ operators S ∅) (a : ↥S) {p : R n m}
    (hp : p ∈ num m i) : alt n m F * embed n m p ∈ sections S {i} := by
  obtain ⟨hu,hv⟩ := mem_num.mp hp
  have he : embed n m (delta n (box a)) ≠ 0 := mt embed_zero.mp (index n m a.val).property
  have h : embed n m p / embed n m (delta n (box a)) ∈ sections S {i} := by
    rw [sections_singleton]
    exact ⟨div_mem_one a.property hu,fun k => ⟨p,delta n (box a),
      by rw [graph_delta]; exact (index n m a.val).property,mul_div_cancel₀ _ he,hv k⟩⟩
  simpa only [mul_assoc,mul_div_cancel₀ _ he] using mul_section (alt_regular hF a) h

def signed (a : ↥S) : Op n m :=
  fun σ => perm n σ (Procesi.weight a 1)

lemma signed_mem (a : ↥S) : signed a ∈ operators S ∅ := by
  apply mem_ops.mpr
  intro p
  rw [sections_empty,applyOp]
  simp only [signed,← map_mul]
  exact Procesi.traceable_ratio a 1 p

lemma alt_unit (a : ↥S) :
    alt n m (embed n m (weigh n m) • signed a) * embed n m (delta n (box a)) = 1 := by
  rw [alt_eval,Shrink.apply_smul,applyOp]
  have he : embed n m (delta n (box a)) ≠ 0 := mt embed_zero.mp (index n m a.val).property
  have hz : Procesi.weight a 1 * embed n m (delta n (box a)) = 1 := by
    change (embed n m 1 / embed n m (delta n (box a))) * _ = _
    rw [div_mul_cancel₀ _ he,map_one]
  simp only [signed,← map_mul,hz,map_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [← map_natCast (embed n m),← map_mul,weigh_mul,map_one]

theorem alt_surjective (a : ↥S) (u : U S) :
    ∃ F ∈ operators S (∅ : Finset (Fin n)),
      alt n m F * embed n m (delta n (box a)) = u.val := by
  refine ⟨u.val • embed n m (weigh n m) • signed a,
    Shrink.smul_op u.property (Shrink.smul_op (poly_mem _ _) (signed_mem a)),?_⟩
  rw [map_smul,smul_eq_mul,mul_assoc,alt_unit,mul_one]

end IsoComm.V19.Hilb.Incidence
