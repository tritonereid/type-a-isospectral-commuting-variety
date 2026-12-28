import Proof.V19DepthMarked

/-!
# Flatness of the normalization over ℂ[b₁,…,bₙ]

The projective determinant pieces embed in the normalization by division by
the appropriate determinant power. Every finite family uses a common
denominator. We transport any relation to that piece and use the equational
criterion for flatness. No dimension or flatness theorem for the commuting
variety is assumed.
-/

noncomputable section
namespace IsoComm.V19.Depth
open MvPolynomial Chart
variable {n d : ℕ}

local instance normAlg (n : ℕ) : Algebra ℂ (Norm n) := (Norm n).algebra'
local instance normMod (n : ℕ) : Module ℂ (Norm n) := Algebra.toModule

lemma chart_y (p : Param n) (a : V19.Y n) :
    chartValue p (bMap n a) = eval (sample p) (rename yVar a) := by
  have he : (chartValue p).comp (bMap n) =
      (aeval (R:=ℂ) (sample p)).comp (rename yVar) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,bMap_X,chartValue_base,AlgHom.comp_apply,rename_X,aeval_X]
    rfl
  rw [← AlgHom.comp_apply,he,AlgHom.comp_apply,aeval_eq_eval]

abbrev Denom (n d : ℕ) := marked n n d 0

lemma denom_exists (P : Denom n d) : ∃ x : Norm n, Cleared x d P.val := by
  have h : Generated d (show Poly n from P.val) := P.property.1
  obtain ⟨a,ha⟩ := h.representative
  exact ⟨algebraMap _ _ a,fun p => by rw [ha,chartValue_base]⟩

lemma clear_unique {a b : Norm n} (P : Poly n) (ha : Cleared a d P) (hb : Cleared b d P) :
    a = b := chartValue_ext fun p =>
  mul_left_cancel₀ (pow_ne_zero _ (det_ne p.1)) ((ha p).symm.trans (hb p))

def realize (n d : ℕ) : Denom n d →ₗ[V19.Y n] Norm n where
  toFun P := (denom_exists P).choose
  map_add' P Q := by
    apply clear_unique _ (denom_exists (P+Q)).choose_spec
    intro p
    rw [Submodule.coe_add,map_add,(denom_exists P).choose_spec,(denom_exists Q).choose_spec,
      ← mul_add]
    exact congrArg (fun z : ℂ => p.1.val.det ^ d * z) ((chartValue p).map_add' _ _).symm
  map_smul' a P := by
    apply clear_unique _ (denom_exists (a • P)).choose_spec
    intro p
    rw [SetLike.val_smul,y_pmul,map_mul,(denom_exists P).choose_spec,RingHom.id_apply,
      ysmulNorm,map_mul,chart_y,mul_assoc,mul_comm (chartValue p _)]

lemma realize_clear (P : Denom n d) : Cleared (realize n d P) d P.val :=
  (denom_exists P).choose_spec

lemma realize_injective (n d : ℕ) : Function.Injective (realize n d) := by
  intro P Q he
  apply Subtype.ext
  apply Chart.ext
  intro p
  rw [realize_clear P,realize_clear Q,he]

lemma in_range_of_clear {x : Norm n} {P : Poly n} (h : Cleared x d P) :
    x ∈ LinearMap.range (realize n d) := by
  let Q : Denom n d := ⟨P,generation_iff.mpr ⟨h.homogeneous,h.pair⟩,fun i => Fin.elim0 i⟩
  exact ⟨Q,clear_unique _ (realize_clear Q) h⟩

lemma realize_mono (n : ℕ) : Monotone fun d => LinearMap.range (realize n d) := by
  intro d e h x hx
  obtain ⟨P,rfl⟩ := hx
  apply in_range_of_clear (P := (G n).det ^ (e-d) * P.val)
  intro p
  rw [map_mul,map_pow,RingHom.map_det,eval_G_sample,realize_clear P,← mul_assoc,
    ← pow_add,Nat.sub_add_cancel h]

lemma common_denominator {l : ℕ} (x : Fin l → Norm n) :
    ∃ d, ∀ i, x i ∈ LinearMap.range (realize n d) := by
  choose d P hP using fun i => clear_chartValue (x i)
  exact ⟨Finset.univ.sup d,fun i => realize_mono n (Finset.le_sup (f:=d) (Finset.mem_univ i))
    (in_range_of_clear (hP i))⟩

theorem flat_norm (n : ℕ) : Module.Flat (V19.Y n) (Norm n) := by
  apply Module.Flat.iff_forall_isTrivialRelation.mpr
  intro l f x h
  obtain ⟨d,hd⟩ := common_denominator x
  choose P hP using hd
  have hF : ∑ i, f i • P i = 0 := by
    apply realize_injective n d
    simp only [map_sum,map_smul,hP,map_zero,h]
  let : Module.Projective (V19.Y n) (Denom n d) := base_projective n n d
  obtain ⟨k,a,y,he,hf⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hF
  refine ⟨k,a,fun j => realize n d (y j),fun i => ?_,hf⟩
  rw [← hP i,he i,map_sum]
  exact Finset.sum_congr rfl (fun j _ => map_smul _ _ _)

end IsoComm.V19.Depth
