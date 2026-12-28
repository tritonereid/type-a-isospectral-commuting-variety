import Proof.V19DepthPolarFree
import Proof.RowStep

/-!
# Projectivity of the determinant pieces in arbitrary row counts

At the top stage the original rows can be discarded, leaving the free
polarized space. At every lower stage polarization in each original row
has a simultaneous left inverse: close all new rows, sum over the originals
and divide by the remaining matrix degree.
-/

noncomputable section
namespace IsoComm.V19.Depth
open MvPolynomial Chart Chart.Stair Chart.Stair.ModulePath Chart.PolarStep Chart.FischerRows
open scoped Chart.Row
variable {n m r q d : ℕ} {P : PolyR n m}

lemma path_row (a : Idx n m) :
    Finsupp.weight (rowWeights n m) (exps a) = fun _ => 1 := by
  funext t
  rw [rowWeights_apply]
  change (∑ i, exps a (gVar t i)) = _
  simp

lemma row_y (p : V19.Y n) :
    IsWeightedHomogeneous (rowWeights n m) (rename yVar p) 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [rename_C]; exact isWeightedHomogeneous_C _ _
  | add _ _ hp hq => rw [map_add]; exact hp.add hq
  | mul_X _ i hp =>
    rw [map_mul,rename_X]
    have hx : IsWeightedHomogeneous (rowWeights n m) (X (R:=ℂ) (yVar i)) 0 :=
      isWeightedHomogeneous_X ℂ (rowWeights n m) (yVar i)
    simpa using hp.mul hx

theorem rows_linear (hs : Space d P) :
    IsWeightedHomogeneous (rowWeights n m) P (fun _ => 1) := by
  obtain ⟨S,F,_,rfl⟩ := hs
  unfold poly
  refine IsWeightedHomogeneous.sum _ _ _ (fun a _ => ?_)
  rw [← exps_mon a]
  simpa only [zero_add] using
    (row_y (m:=m) (F a)).mul (isWeightedHomogeneous_monomial _ _ _ (path_row a))

def marked (n r d q : ℕ) : Submodule (V19.Y n) (PolyR n (r+q)) where
  carrier := {P | Generated d P ∧ Marked r q P}
  zero_mem' := ⟨.zero _,fun _ => by simp⟩
  add_mem' := by
    intro P Q hp hq
    exact ⟨hp.1.add hq.1,fun i => by rw [map_add,hp.2 i,hq.2 i,add_add_add_comm]⟩
  smul_mem' p P h := by
    rw [y_smul]
    exact ⟨(Row.generated n (r+q) d).smul_mem _ h.1,
      fun i => by rw [Row.subst_smul,h.2 i,smul_add]⟩

lemma act_y (L : Fin r → Fin m → ℂ) (p : V19.Y n) (Q : PolyR n r) :
    act L (p • Q) = p • act L Q := by
  have he : (act (n:=n) L).comp (rename yVar) = rename yVar := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,rename_X,rename_X]
    exact act_eig L _
  rw [y_pmul,y_pmul,map_mul,← AlgHom.comp_apply,he]

lemma marked_put (r : ℕ) (P : polarPiece n q d) :
    Marked r q (act (putNew r q) P.val) := by
  intro i
  have h := (rowWeights_iff _).mp (rows_linear P.property.1) i
  rw [← map_add,← h]
  have he : (Row.subst (Row.double (Fin.natAdd r i))).comp (act (n:=n) (putNew r q)) =
      (act (putNew r q)).comp (Row.subst (Row.double i)) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨a,j⟩|s)
    · rw [AlgHom.comp_apply,AlgHom.comp_apply]
      change Row.subst (Row.double (Fin.natAdd r i)) (act (putNew r q) (Row.v a j)) =
        act (putNew r q) (Row.subst (Row.double i) (Row.v a j))
      by_cases ha : a = i <;> simp [Row.double,ha,map_ofNat]
    · simp
  exact DFunLike.congr_fun he P.val

def takeMap (n r d : ℕ) : marked n r d (n*d) →ₗ[V19.Y n] polarPiece n (n*d) d where
  toFun P := ⟨act (takeNew r (n*d)) P.val,
    poly_exists (act_weight _ P.property.1.weight) (takeNew_linear P.property.2),
    act_generated _ P.property.1⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (act_y _ _ _)

def putMap (n r d : ℕ) : polarPiece n (n*d) d →ₗ[V19.Y n] marked n r d (n*d) where
  toFun P := ⟨act (putNew r (n*d)) P.val,act_generated _ P.property.2,marked_put r P⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (act_y _ _ _)

theorem top_projective (n r d : ℕ) : Module.Projective (V19.Y n) (marked n r d (n*d)) := by
  apply Module.Projective.of_split (takeMap n r d) (putMap n r d)
  apply LinearMap.ext
  intro P
  exact Subtype.ext (putNew_takeNew P.property.1.weight P.property.2 rfl)

lemma marked_close (P : marked n r d (q+1)) (a : Fin r) :
    Marked r q (Row.subst (Row.close (Fin.castAdd q a)) P.val) := by
  intro i
  have he := P.property.2 i.castSucc
  rw [Fin.natAdd_castSucc] at he
  rw [← map_add,← he]
  have ha := blocks_disjoint a i
  generalize Fin.natAdd r i = w at ha ⊢
  apply Row.subst_swap
  intro s j
  cases s using Fin.lastCases with
  | last => simp [Row.double,ha,Ne.symm (Fin.castSucc_ne_last w)]
  | cast k => by_cases h : k = w <;> simp [Row.double,h,map_ofNat]

def splitMap (n r d q : ℕ) : marked n r d q →ₗ[V19.Y n] (Fin r → marked n r d (q+1)) where
  toFun P i := ⟨Row.polar (Fin.castAdd q i) P.val,
    Row.polar_generated _ P.property.1,P.property.2.polar i⟩
  map_add' _ _ := funext fun _ => Subtype.ext (Row.polar_add _ _ _)
  map_smul' p P := by
    funext i
    apply Subtype.ext
    change Row.polar (Fin.castAdd q i) (p • P.val) = p • Row.polar (Fin.castAdd q i) P.val
    rw [y_smul,y_smul,Row.polar_smul]

def closeMap (n d q : ℕ) (i : Fin r) :
    marked n r d (q+1) →ₗ[V19.Y n] marked n r d q where
  toFun P := ⟨Row.subst (Row.close (Fin.castAdd q i)) P.val,
    Row.close_generated _ P.property.1,marked_close P i⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' p P := by
    apply Subtype.ext
    change Row.subst (Row.close (Fin.castAdd q i)) (p • P.val) =
      p • Row.subst (Row.close (Fin.castAdd q i)) P.val
    rw [y_smul,y_smul,Row.subst_smul]

def mergeMap (n r d q : ℕ) : (Fin r → marked n r d (q+1)) →ₗ[V19.Y n] marked n r d q :=
  (C (((n*d-q : ℕ) : ℂ)⁻¹) : V19.Y n) •
    (∑ i : Fin r, (closeMap n d q i).comp (LinearMap.proj i))

theorem merge_split (r : ℕ) (h : q < n*d) :
    (mergeMap n r d q).comp (splitMap n r d q) = LinearMap.id := by
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  rw [LinearMap.comp_apply,mergeMap,LinearMap.smul_apply,LinearMap.sum_apply,
    SetLike.val_smul,Submodule.coe_sum,LinearMap.id_apply]
  change (C (((n*d-q : ℕ) : ℂ)⁻¹) : V19.Y n) •
    (∑ i : Fin r, Row.euler (Fin.castAdd q i) P.val) = P.val
  rw [euler_sum P.property.1.weight P.property.2,y_pmul,rename_C,mul_comm,
    ← MvPolynomial.smul_eq_C_mul,smul_smul]
  have hz : ((n*d-q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.sub_ne_zero_of_lt h
  rw [inv_mul_cancel₀ hz,one_smul]

theorem marked_projective (r : ℕ) (h : q ≤ n*d) :
    Module.Projective (V19.Y n) (marked n r d q) := by
  induction h using Nat.decreasingInduction with
  | self => exact top_projective n r d
  | of_succ q hq ih =>
    exact Module.Projective.of_split _ _ (merge_split r hq)

theorem base_projective (n r d : ℕ) :
    Module.Projective (V19.Y n) (marked n r d 0) :=
  marked_projective r (Nat.zero_le _)

end IsoComm.V19.Depth
