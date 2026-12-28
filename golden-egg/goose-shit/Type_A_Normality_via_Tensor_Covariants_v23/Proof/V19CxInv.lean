import Proof.V19CxSym
import Proof.V19CxLocal

/-!
# The input fixed part commutes with taking cohomology on all stalks

On localized cohomology the two chain maps compose in one order to
the identity and in the opposite order to the Reynolds projector.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

variable (S : Submonoid (TestPoly n m)) (a : ℕ)

lemma toPoly_loc_fromPoly (x : (polyCube n m).Local S a) :
    (toPoly n m).loc S a ((fromPoly n m).loc S a x) = x := by
  induction x using LocalizedModule.induction_on with
  | _ x s => rw [LocalizedModule.map_mk,LocalizedModule.map_mk,toPoly_fromPoly]

lemma fromPoly_loc_toPoly (x : (covCube n m).Local S a) :
    (fromPoly n m).loc S a ((toPoly n m).loc S a x) =
      (algebraMap (TestPoly n m) (Localization S) (weigh n m)) •
        ∑ τ, (permute n τ).loc S a x := by
  have e : (fromPoly n m).degree a ∘ₗ (toPoly n m).degree a =
      weigh n m • ∑ τ, (permute n τ).degree a := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply]
    exact fromPoly_toPoly a z
  rw [IsScalarTower.algebraMap_smul,← LinearMap.sum_apply,← LinearMap.smul_apply]
  unfold Cube.Hom.loc
  rw [← map_sum,← map_smul,← e]
  induction x using LocalizedModule.induction_on with
  | _ x s => rw [LocalizedModule.map_mk,LocalizedModule.map_mk,LocalizedModule.map_mk]; rfl

lemma permute_loc_fromPoly (τ : Orderings m) (x : (polyCube n m).Local S a) :
    (permute n τ).loc S a ((fromPoly n m).loc S a x) = (fromPoly n m).loc S a x := by
  induction x using LocalizedModule.induction_on with
  | _ x s =>
    rw [LocalizedModule.map_mk,LocalizedModule.map_mk]
    exact congrArg (fun y => LocalizedModule.mk y s) (termS_fromPoly a τ x)

lemma toPoly_onH_fromPoly (x : (polyCube n m).H S a) :
    (toPoly n m).onH S a ((fromPoly n m).onH S a x) = x := by
  obtain ⟨z,rfl⟩ := (polyCube n m).cl_surjective S a x
  rw [Cube.Hom.onH_cl,Cube.Hom.onH_cl]
  exact congrArg _ (Subtype.ext (toPoly_loc_fromPoly S (a+1) z.val))

lemma permute_onH_fromPoly (τ : Orderings m) (x : (polyCube n m).H S a) :
    (permute n τ).onH S a ((fromPoly n m).onH S a x) = (fromPoly n m).onH S a x := by
  obtain ⟨z,rfl⟩ := (polyCube n m).cl_surjective S a x
  rw [Cube.Hom.onH_cl,Cube.Hom.onH_cl]
  exact congrArg _ (Subtype.ext (permute_loc_fromPoly S (a+1) τ z.val))

lemma fromPoly_onH_toPoly (x : (covCube n m).H S a) :
    (fromPoly n m).onH S a ((toPoly n m).onH S a x) =
      (algebraMap (TestPoly n m) (Localization S) (weigh n m)) •
        ∑ τ, (permute n τ).onH S a x := by
  obtain ⟨z,rfl⟩ := (covCube n m).cl_surjective S a x
  simp only [Cube.Hom.onH_cl, ← map_sum, ← map_smul]
  congr 1
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower,Submodule.coe_sum]
  exact fromPoly_loc_toPoly S (a+1) z.val

def fixedH : Submodule (Localization S) ((covCube n m).H S a) where
  carrier := {x | ∀ τ, (permute n τ).onH S a x = x}
  zero_mem' τ := map_zero _
  add_mem' := by intro x y hx hy τ; rw [map_add,hx τ,hy τ]
  smul_mem' := by intro f x hx τ; rw [map_smul,hx τ]

lemma mem_fixedH (x : (covCube n m).H S a) :
    x ∈ fixedH S a ↔ ∀ τ, (permute n τ).onH S a x = x := Iff.rfl

lemma fromPoly_onH_toPoly_fixed (x : (covCube n m).H S a) (h : x ∈ fixedH S a) :
    (fromPoly n m).onH S a ((toPoly n m).onH S a x) = x := by
  rw [fromPoly_onH_toPoly]
  simp only [(mem_fixedH S a x).mp h,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul (Localization S),smul_smul]
  rw [← map_natCast (algebraMap (TestPoly n m) (Localization S)),← map_mul,
    weigh_mul,map_one,one_smul]

def fixedHEquiv : fixedH S a ≃ₗ[Localization S] (polyCube n m).H S a where
  toFun x := (toPoly n m).onH S a x.val
  invFun x := ⟨(fromPoly n m).onH S a x,fun τ => permute_onH_fromPoly S a τ x⟩
  map_add' x y := map_add _ x.val y.val
  map_smul' f x := map_smul _ f x.val
  left_inv x := Subtype.ext (fromPoly_onH_toPoly_fixed S a x.val x.property)
  right_inv x := toPoly_onH_fromPoly S a x

theorem fixedH_vanish_iff :
    Subsingleton (fixedH S a) ↔
      Function.Exact ((polyCube n m).delta S a) ((polyCube n m).delta S (a+1)) := by
  rw [Cube.exact_iff]
  exact (fixedHEquiv S a).toEquiv.subsingleton_congr

end IsoComm.V19.Cx
