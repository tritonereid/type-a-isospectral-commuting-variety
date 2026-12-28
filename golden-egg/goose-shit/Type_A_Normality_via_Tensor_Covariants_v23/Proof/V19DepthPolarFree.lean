import Proof.Interpolation
import Proof.V19DepthY
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# A free basis for the fully polarized determinant span over the second coordinates

For every path we use a sharp representative from the three-column construction.
Along each pair the leading coefficient is divisible by the prescribed power of
the coordinate difference. The product divides by relative primality, giving a
triangular elimination with no division in the coefficient ring.
-/

noncomputable section
namespace IsoComm.V19.Depth
open MvPolynomial Chart Chart.Stair Chart.Stair.ModulePath
open scoped Chart.Row

variable {n m d : ℕ} {P : PolyR n m}

scoped instance yPolyAlgebra : Algebra (V19.Y n) (PolyR n m) :=
  (rename (R := ℂ) (yVar (n := n) (r := m))).toRingHom.toAlgebra

lemma y_pmul (p : V19.Y n) (Q : PolyR n m) : p • Q = Q * rename yVar p := mul_comm _ _

lemma y_smul (p : V19.Y n) (Q : PolyR n m) : p • Q = bCoeff n p • Q := by
  rw [y_pmul,Row.smul_eq,mul_comm,Row.includeCoeff,bCoeff,rename_rename]
  rfl

lemma path_degree {a : Idx n m} (ha : Balanced d a) :
    Finsupp.weight (columnWeight n m) (exps a) = fun _ => d := by
  funext i
  rw [weight_apply,← ha i,degree,Finset.card_filter]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  change exps a (gVar t i) = _
  simp only [exps_g,eq_comm]

theorem generated (hs : Space d P) (hp : PairDivisible d P) : Generated d P := by
  refine generation_iff.mpr ⟨?_,hp⟩
  obtain ⟨S,F,h,rfl⟩ := hs
  unfold poly
  refine IsWeightedHomogeneous.sum _ _ _ (fun a ha => ?_)
  rw [← exps_mon a]
  have hy := (y_zero (m := m) (F a)).weight
  exact (show (fun _ : Fin n => 0) + (fun _ : Fin n => d) = fun _ => d from zero_add _) ▸
    hy.mul (isWeightedHomogeneous_monomial _ _ _ (path_degree (h a ha)))

def polarPiece (n m d : ℕ) : Submodule (V19.Y n) (PolyR n m) where
  carrier := {P | Space d P ∧ Generated d P}
  zero_mem' := ⟨.zero _,.zero _⟩
  add_mem' := fun h g => ⟨h.1.add g.1,h.2.add g.2⟩
  smul_mem' p P h := by
    rw [y_pmul]
    exact ⟨h.1.mul p, by simpa only [Nat.add_zero] using h.2.mul (y_zero p)⟩

abbrev Tag (n m d : ℕ) := {a : Idx n m // Balanced d a}

def pivots (a : Tag n m d) : polarPiece n m d :=
  ⟨(all_sharp a.property).choose,
    (all_sharp a.property).choose_spec.1,
    generated (all_sharp a.property).choose_spec.1 (all_sharp a.property).choose_spec.2.2.2⟩

lemma pivots_lead (a : Tag n m d) : Leading a.val (pivots a).val :=
  (all_sharp a.property).choose_spec.2.1

lemma pivots_diag (a : Tag n m d) :
    slice a.val (pivots a).val = factor (blockers a.val.1 a.val.2) a.val.2 :=
  (all_sharp a.property).choose_spec.2.2.1

lemma diag_ne (a : Tag n m d) : slice a.val (pivots a).val ≠ 0 := by
  rw [pivots_diag, factor_blockers]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
    pow_ne_zero _ (sub_ne_zero.mpr (X_injective.ne (Finset.mem_filter.mp hj).2.ne))

lemma slice_smul (a : Idx n m) (p : V19.Y n) (P : polarPiece n m d) :
    slice a (p • P).val = slice a P.val * p := by
  rw [SetLike.val_smul,y_pmul,P.property.1.slice_mul]


theorem pivots_independent (n m d : ℕ) :
    LinearIndependent (V19.Y n) (pivots (n := n) (m := m) (d := d)) := by
  classical
  apply linearIndependent_iff'.mpr
  intro S f h i hi
  by_contra hne
  let T := S.filter fun j => f j ≠ 0
  have hT : (T.image Subtype.val).Nonempty :=
    ⟨i.val,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,hne⟩)⟩
  obtain ⟨a,ha,hl⟩ := largest hT
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  have hf := congrArg (fun P : polarPiece n m d => slice b.val P.val) h
  simp only [Submodule.coe_sum,slice_sum,Submodule.coe_zero,slice_zero] at hf
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_filter.mp hb).1 (fun c hc hcb => ?_)] at hf
  · rw [slice_smul] at hf
    exact mul_ne_zero (diag_ne b) (Finset.mem_filter.mp hb).2 hf
  · rw [slice_smul]
    by_cases hc0 : f c = 0
    · rw [hc0,mul_zero]
    have ht : c ∈ T := Finset.mem_filter.mpr ⟨hc,hc0⟩
    rw [(pivots_lead c).zero (hl _ (Finset.mem_image_of_mem _ ht)
      (mt Subtype.ext hcb)),zero_mul]

lemma pivots_dvd (P : polarPiece n m d) (a : Tag n m d) (hl : Leading a.val P.val) :
    slice a.val (pivots a).val ∣ slice a.val P.val := by
  rw [pivots_diag]
  apply all_factors
  exact fun _ _ hij => (along_of_pair P.property.2.pair hij).dvd P.property.1 hl hij

theorem pivots_spanning (n m d : ℕ) :
    ⊤ ≤ Submodule.span (V19.Y n) (Set.range (pivots (n := n) (m := m) (d := d))) := by
  let S := Submodule.span (V19.Y n) (Set.range (pivots (n := n) (m := m) (d := d)))
  suffices h : ∀ a : Idx n m, ∀ P : polarPiece n m d, slice a P.val ≠ 0 →
      Leading a P.val → P ∈ S by
    intro P _
    by_cases hp : P.val = 0
    · rw [show P = 0 from Subtype.ext hp]; exact S.zero_mem
    obtain ⟨a,ha,hl⟩ := P.property.1.maximal hp
    exact h a P ha hl
  intro a
  induction a using (lower_wf n m).induction with
  | h a ih =>
    intro P ha hl
    let A : Tag n m d := ⟨a,P.property.1.balanced ha⟩
    obtain ⟨p,hp⟩ := pivots_dvd P A hl
    let Q := p • pivots A
    have hq : Leading a Q.val := by
      unfold Q
      rw [SetLike.val_smul,y_pmul]
      exact (pivots_lead A).mul (pivots A).property.1 p
    have he : slice a Q.val = slice a P.val := by
      rw [show Q = p • pivots A from rfl, slice_smul]
      exact hp.symm
    have hmem : P - Q ∈ S := by
      by_cases h0 : (P-Q).val = 0
      · rw [show P - Q = 0 from Subtype.ext h0]; exact S.zero_mem
      obtain ⟨b,hb,hbl⟩ := (P-Q).property.1.maximal h0
      exact ih b (hl.cancel hq he hb) _ hb hbl
    have hQ : Q ∈ S := S.smul_mem p (Submodule.subset_span (Set.mem_range_self A))
    exact (sub_add_cancel P Q) ▸ S.add_mem hmem hQ

def polarBasis (n m d : ℕ) :
    Module.Basis (Tag n m d) (V19.Y n) (polarPiece n m d) :=
  Module.Basis.mk (pivots_independent n m d) (pivots_spanning n m d)

instance polar_free (n m d : ℕ) : Module.Free (V19.Y n) (polarPiece n m d) :=
  Module.Free.of_basis (polarBasis n m d)

end IsoComm.V19.Depth
