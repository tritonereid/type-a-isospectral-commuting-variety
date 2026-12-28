import Proof.Separate

/-!
# Restriction to a subset of labelled columns

Specializing the remaining columns to arbitrary complex values preserves
column degrees and all collision conditions involving the chosen labels.
-/

noncomputable section
open Matrix MvPolynomial
namespace IsoComm.Chart.Block
open Separate

variable {n r m k : ℕ}

def slots (a : Fin m ↪ Fin n) : VarsR m r ↪ VarsR n r where
  toFun := Sum.map (Prod.map id a) (Sum.map a a)
  inj' := (Function.injective_id.prodMap a.injective).sumMap (a.injective.sumMap a.injective)

@[simp] lemma slot_g (a : Fin m ↪ Fin n) (u : Fin r) (j : Fin m) :
    slots a (gVar u j) = gVar u (a j) := rfl
@[simp] lemma slot_x (a : Fin m ↪ Fin n) (j : Fin m) :
    slots (r := r) a (xVar j) = xVar (a j) := rfl
@[simp] lemma slot_y (a : Fin m ↪ Fin n) (j : Fin m) :
    slots (r := r) a (yVar j) = yVar (a j) := rfl

lemma complementary {a : Fin m ↪ Fin n} {b : Fin k ↪ Fin n} (h : Complementary a b) :
    Complementary (slots (r := r) a) (slots b) := by
  constructor
  · rintro (⟨u,i⟩|i|i) (⟨v,j⟩|j|j) <;> simp [slots,h.disjoint]
  · rintro (⟨u,i⟩|i|i) <;> rcases h.cover i with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact .inl ⟨gVar u j,rfl⟩
    · exact .inr ⟨gVar u j,rfl⟩
    · exact .inl ⟨xVar j,rfl⟩
    · exact .inr ⟨xVar j,rfl⟩
    · exact .inl ⟨yVar j,rfl⟩
    · exact .inr ⟨yVar j,rfl⟩

def index : VarsR n r → Fin n
  | .inl (_,i) => i
  | .inr (.inl i) => i
  | .inr (.inr i) => i

lemma index_slots (a : Fin m ↪ Fin n) (s : VarsR m r) : index (slots a s) = a (index s) := by
  rcases s with ⟨u,j⟩|j|j <;> rfl

lemma outside {a : Fin m ↪ Fin n} {s : VarsR n r} (hs : ¬∃ t, slots a t = s)
    (i : Fin m) : index s ≠ a i := by
  intro h
  apply hs
  rcases s with ⟨u,j⟩|j|j <;> change j = a i at h <;> subst j
  · exact ⟨gVar u i,rfl⟩
  · exact ⟨xVar i,rfl⟩
  · exact ⟨yVar i,rfl⟩

variable (a : Fin m ↪ Fin n) (p : VarsR n r → ℂ) {d : ℕ} {P : PolyR n r}

lemma weight_slots (s : VarsR m r) (i : Fin m) :
    columnWeight n r (slots a s) (a i) = columnWeight m r s i := by
  rcases s with ⟨u,j⟩|j|j <;> simp [slots,columnWeight,Pi.single_apply,a.injective.eq_iff]

theorem slice_weight (h : IsWeightedHomogeneous (columnWeight n r) P (fun _ => d)) :
    IsWeightedHomogeneous (columnWeight m r) (slice (slots a) p P) (fun _ => d) := by
  apply weight_of_colRescale
  intro i
  have he : (aeval (colRescale i 2)).comp (slice (slots a) p) =
      (slice (slots a) p).comp (aeval (colRescale (a i) 2)) := by
    apply MvPolynomial.algHom_ext
    intro s
    by_cases hs : ∃ t, slots a t = s
    · obtain ⟨t,rfl⟩ := hs
      simp only [AlgHom.comp_apply,slice_X,aeval_X,colRescale,map_mul,slice_C,weight_slots]
    have hw : columnWeight n r s (a i) = 0 := by
      have hn := (outside hs i).symm
      rcases s with ⟨u,j⟩|j|j
      · change a i ≠ j at hn
        simp [columnWeight,hn]
      · rfl
      · rfl
    simp only [AlgHom.comp_apply,slice_ext_X _ _ _ hs,aeval_C,aeval_X,colRescale,hw,
      pow_zero,map_one,one_mul]
    rfl
  rw [← AlgHom.comp_apply,he,AlgHom.comp_apply,colRescale_of_weight h,map_mul,slice_C]

def extendPoint (g : Matrix (Fin r) (Fin m) ℂ) (x y : Fin m → ℂ) : VarsR n r → ℂ :=
  Function.extend (slots a) (Sum.elim (Function.uncurry g) (Sum.elim x y)) p

lemma extend_g (g : Matrix (Fin r) (Fin m) ℂ) (x y : Fin m → ℂ) (u : Fin r) (i : Fin m) :
    extendPoint a p g x y (gVar u (a i)) = g u i := by
  rw [← slot_g,extendPoint,(slots a).injective.extend_apply]; rfl

lemma extend_x (g : Matrix (Fin r) (Fin m) ℂ) (x y : Fin m → ℂ) (i : Fin m) :
    extendPoint a p g x y (xVar (a i)) = x i := by
  rw [← slot_x,extendPoint,(slots a).injective.extend_apply]; rfl

lemma extend_y (g : Matrix (Fin r) (Fin m) ℂ) (x y : Fin m → ℂ) (i : Fin m) :
    extendPoint a p g x y (yVar (a i)) = y i := by
  rw [← slot_y,extendPoint,(slots a).injective.extend_apply]; rfl


theorem slice_pair (h : PairDivisible d P) : PairDivisible d (slice (slots a) p P) := by
  intro i j hij g x y c u v
  let z := extendPoint a p g x y
  let G := Matrix.of fun t l => z (gVar t l)
  let U := fun l => z (xVar l)
  let V := fun l => z (yVar l)
  have he : (aeval (pairVar i j g x y c u v)).comp (slice (slots a) p) =
      aeval (pairVar (a i) (a j) G U V c u v) := by
    apply MvPolynomial.algHom_ext
    intro s
    by_cases hs : ∃ t, slots a t = s
    · obtain ⟨t,rfl⟩ := hs
      rw [AlgHom.comp_apply,slice_X,aeval_X,aeval_X]
      rcases t with ⟨r,k⟩|k|k <;>
        simp [slots,pairVar,G,U,V,z,extend_g,extend_x,extend_y,a.injective.eq_iff]
    have hout := outside hs j
    have hz : z s = p s := Function.extend_apply' _ _ _ hs
    rw [AlgHom.comp_apply,slice_ext_X _ _ _ hs,aeval_C,aeval_X]
    rcases s with ⟨r,k⟩|k|k <;> change k ≠ a j at hout <;>
      simp only [pairVar,G,U,V,hout,↓reduceIte,of_apply] <;>
      exact (congrArg Polynomial.C hz).symm
  rw [pairPolynomial,← AlgHom.comp_apply,he]
  exact h _ _ (a.injective.ne hij) G U V c u v

end IsoComm.Chart.Block
