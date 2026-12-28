import Proof.RowBound
import Proof.ProjectionDepth

/-!
# The chain endomorphism of an exact partial contraction

When the numerator U vanishes on all surviving columns, the last value
of the path is a projector up to scalar. The action on the zeroth
cokernel is scalar, by the same integration identity.
-/

noncomputable section
namespace IsoComm.Chart.Row.Contraction

open MvPolynomial Acyclic Quadrature
variable {n r q d : ℕ} {P : PolyR n r} {a b : Fin r} {S : Finset (Fin n)}
variable (H : Contraction n) (f : Frame r q)

structure Selects (S : Finset (Fin n)) : Prop where
  zero : ∀ j ∈ S, H.U j = 0
  kill : H.annihilates S

lemma mult_W (s : ℂ) (k : Fin r) : Multiplier (H.W s f k) := by
  rw [W]; split
  · exact H.mult_M _
  · exact Multiplier.const _

lemma T_form (s : ℂ) (hp : Form d f.u P) : Form d f.u (subst (H.T s f) P) where
  generated := decorated_generated _ (H.decorated s _ _ _ (H.mult_W f s)) hp.generated
  linear i := by rw [T,H.double_comm s _ (f.left i) (f.right i), hp.linear,map_add]
  alt i j hij := by
    rw [T,H.exchange_comm s _ (f.left i) (f.right i) (f.left j) (f.right j)
      (by rw [W_aux,W_aux]), hp.alt _ _ hij,map_neg]

lemma W_at_end (h : H.Selects S) (k : Fin r) (j : Fin n) :
    H.W 1 f k j = 0 ∨ H.W 1 f k j = H.D := by
  rw [W]
  split
  · by_cases hj : j ∈ S
    · right; simp [M,L,h.zero _ hj]
    · exact Or.inl (h.kill j hj)
  · exact Or.inr rfl

lemma T_twice (h : H.Selects S) (i : Fin r) (j : Fin n) :
    subst (H.T 1 f) (H.T 1 f i j) = includeCoeff r H.D * H.T 1 f i j := by
  by_cases hi : i = f.a
  · subst i
    have he : H.T 1 f f.a j =
        includeCoeff r H.D * v f.a j - includeCoeff r (H.U j) * rel f.a f.b j := by
      simp [T,rows]
    conv_lhs => rw [he]
    rw [map_sub,map_mul,map_mul,subst_coeff,subst_coeff,subst_v,T_relation]
    by_cases hj : j ∈ S
    · simp [h.zero _ hj]
    · simp [h.kill _ hj]
  by_cases hb : i = f.b
  · subst i
    have he : H.T 1 f f.b j =
        includeCoeff r H.D * v f.b j + includeCoeff r (H.c * H.U j) * rel f.a f.b j := by
      simp [T,rows,hi]
    conv_lhs => rw [he]
    rw [map_add,map_mul,map_mul,subst_coeff,subst_coeff,subst_v,T_relation]
    by_cases hj : j ∈ S
    · simp [h.zero _ hj]
    · simp [h.kill _ hj]
  rcases H.W_at_end f h i j with hw|hw <;> simp [T,rows,hi,hb,hw,subst_coeff]

lemma T_square (h : H.Selects S) (hp : Generated d P) :
    subst (H.T 1 f) (subst (H.T 1 f) P) = H.D ^ (n*d) • subst (H.T 1 f) P := by
  have he : subst (H.T 1 f) (subst (H.T 1 f) P) =
      subst (H.T 1 f) (subst (dilate H.D) P) := by
    apply subst_swap
    intro i j
    rw [H.T_twice f h, dilate,map_mul,subst_coeff,subst_v]
  rw [he,dilate_generated _ hp,map_mul,map_pow,subst_coeff,smul_eq,map_pow]

lemma W_base (hab : a ≠ b) (q : ℕ) (k : Fin r) :
    H.W 1 (frame hab q) (k.castAdd q) = fun _ => H.D := by
  rw [W, ite_eq_right]
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  exact base_ne_aux k i hi.symm

lemma T_base (hab : a ≠ b) (q : ℕ) (k : Fin r) (j : Fin n) :
    H.T 1 (frame hab q) (k.castAdd q) j =
      if k = a then includeCoeff _ H.D * v (a.castAdd q) j -
        includeCoeff _ (H.U j) * rel (a.castAdd q) (b.castAdd q) j
      else if k = b then includeCoeff _ H.D * v (b.castAdd q) j +
        includeCoeff _ (H.c * H.U j) * rel (a.castAdd q) (b.castAdd q) j
      else includeCoeff _ H.D * v (k.castAdd q) j := by
  simp only [T,rows,W_base,map_one,one_mul]
  simp [frame]

lemma T_new (hab : a ≠ b) (q : ℕ) (k : Fin q) (j : Fin n) :
    H.T 1 (frame hab q) (Fin.natAdd r k) j =
      includeCoeff _ (H.M 1 j) * v (Fin.natAdd r k) j :=
  H.T_aux 1 (frame hab q) k j

lemma T_chain (hab : a ≠ b) (q : ℕ) (P : PolyR n (r+q+1)) :
    subst (relation (a.castAdd q) (b.castAdd q)) (subst (H.T 1 (frame hab (q+1))) P) =
      subst (H.T 1 (frame hab q)) (subst (relation (a.castAdd q) (b.castAdd q)) P) := by
  apply subst_swap
  intro k j
  cases k using Fin.lastCases with
  | last =>
    have he : H.T 1 (frame hab (q+1)) (Fin.last (r+q)) j =
        includeCoeff _ (H.M 1 j) * v (Fin.last (r+q)) j := by
      simpa using! H.T_new hab (q+1) (Fin.last q) j
    erw [he,map_mul,subst_coeff,subst_v,relation_last]
    exact (H.T_relation 1 (frame hab q) j).symm
  | cast k =>
    rw [relation_cast,subst_v]
    cases k using Fin.addCases with
    | left k =>
      change subst _ (H.T 1 (frame hab (q+1)) (k.castAdd (q+1)) j) = _
      rw [T_base,T_base]
      by_cases ha : k = a <;> by_cases hb : k = b <;> simp [ha,hb,rel,subst_coeff,← Fin.castSucc_castAdd,hab.symm]
    | right k =>
      erw [← Fin.natAdd_castSucc,T_new,T_new,map_mul,subst_coeff,subst_v,
        Fin.natAdd_castSucc,relation_cast]

def endMap (d : ℕ) (hab : a ≠ b) (q : ℕ) : Module.End (Coeff n) ((products n d a b).K q) :=
  (linear (H.T 1 (frame hab q))).restrict fun _ hp => by
    have h := H.T_form (frame hab q) 1
      (show Form d (frame hab q).u _ from ⟨hp.1,hp.2.1,hp.2.2⟩)
    exact ⟨h.generated,h.linear,h.alt⟩

def projection (h : H.Selects S) (d : ℕ) (hab : a ≠ b) :
    Projection (products n d a b).K (products n d a b).differential (H.D ^ (n*d)) where
  e := H.endMap d hab
  commute q P := Subtype.ext (H.T_chain hab q P.val)
  square q P := Subtype.ext (H.T_square (frame hab q) h (d := d) (P := P.val) P.property.1)

lemma integrate_difference (hp : Form d f.u P) (hz : ∀ i, subst (f.plug i) P = 0) :
    subst (H.T 1 f) P - H.D ^ (n*d) • P =
    - (∑ i ∈ Finset.range (n*d+1), (C (weight (n*d) i) : Coeff n) •
      subst (relation f.a f.b) (H.step (i : ℂ) f P)) := by
  have he := Quadrature.polynomial (H.family f P) (H.family_degree f hp.generated)
  have h1 := H.family_eval 1 f P
  rw [map_one] at h1
  rw [h1,H.family_zero f hp.generated] at he
  rw [he,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [H.step_derivative _ f hp hz, map_natCast, smul_neg, neg_neg, smul_eq, include_C,
    Algebra.smul_def, algebraMap_eq]

lemma projection_base (h : H.Selects S) (d : ℕ) (hab : a ≠ b)
    (P : (products n d a b).K 0) :
    (H.projection h d hab).e 0 P - H.D ^ (n*d) • P ∈
      LinearMap.range ((products n d a b).differential 0) := by
  have hp : Form d (frame hab 0).u P.val := ⟨P.property.1,P.property.2.1,P.property.2.2⟩
  have he := H.integrate_difference (frame hab 0) hp (fun i => i.elim0)
  refine ⟨-H.integral d hab 0 P,Subtype.ext ?_⟩
  simp only [integral, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, map_neg,
    Submodule.coe_neg,Submodule.coe_sum,SetLike.val_smul]
  exact he.symm

lemma projection_top (h : H.Selects S) (d : ℕ) (hab : a ≠ b)
    (P : (products n d a b).K (S.card+1)) :
    (H.projection h d hab).e S.card ((products n d a b).differential S.card P) = 0 := by
  apply Subtype.ext
  let f := frame hab S.card
  have hp : Form d (nextSlots f.u) P.val := by
    change Form d (nextSlots (Fin.natAdd r : Fin S.card → Fin (r+S.card))) _
    rw [next_natAdd]
    exact ⟨P.property.1,P.property.2.1,P.property.2.2⟩
  have he := H.family_boundary_zero f S le_rfl h.kill hp
  have h1 := H.family_eval 1 f (subst (relation f.a f.b) P.val)
  rw [map_one] at h1
  exact h1.symm.trans he

end IsoComm.Chart.Row.Contraction
