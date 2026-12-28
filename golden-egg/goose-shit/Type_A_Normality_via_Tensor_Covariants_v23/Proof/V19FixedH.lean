import Proof.V19FixedIso

/-!
# Invariants in the cohomology on stalks of the ordered charts
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Cx Coloring
variable {n m : ℕ} (J : Finset (Fin n)) (S : Submonoid (TestPoly n m)) (a : ℕ)

lemma atOne_loc_liftOne (x : (plain m J).cube.Local S a) :
    (atOne m J).loc S a ((liftOne m J).loc S a x) = x := by
  induction x using LocalizedModule.induction_on with
  | _ x s => rw [LocalizedModule.map_mk,LocalizedModule.map_mk,right_inverse]

lemma liftOne_loc_atOne (x : (twist m J).cube.Local S a) :
    (liftOne m J).loc S a ((atOne m J).loc S a x) =
      (algebraMap (TestPoly n m) (Localization S) (weigh n m)) •
        ∑ τ, (inputS J τ).loc S a x := by
  have e : (liftOne m J).degree a ∘ₗ (atOne m J).degree a =
      weigh n m • ∑ τ, (inputS J τ).degree a := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply]
    exact trace_proj a z
  rw [IsScalarTower.algebraMap_smul,← LinearMap.sum_apply,← LinearMap.smul_apply]
  unfold Cube.Hom.loc
  rw [← map_sum,← map_smul,← e]
  induction x using LocalizedModule.induction_on with
  | _ x s => rw [LocalizedModule.map_mk,LocalizedModule.map_mk,LocalizedModule.map_mk]; rfl

lemma inputS_loc_liftOne (τ : Orderings m) (x : (plain m J).cube.Local S a) :
    (inputS J τ).loc S a ((liftOne m J).loc S a x) = (liftOne m J).loc S a x := by
  induction x using LocalizedModule.induction_on with
  | _ x s =>
    rw [LocalizedModule.map_mk,LocalizedModule.map_mk]
    exact congrArg (fun y => LocalizedModule.mk y s) (invariant_lift a τ x)

lemma atOne_onH_liftOne (x : (plain m J).cube.H S a) :
    (atOne m J).onH S a ((liftOne m J).onH S a x) = x := by
  obtain ⟨z,rfl⟩ := (plain m J).cube.cl_surjective S a x
  rw [Cube.Hom.onH_cl,Cube.Hom.onH_cl]
  exact congrArg _ (Subtype.ext (atOne_loc_liftOne J S (a+1) z.val))

lemma inputS_onH_liftOne (τ : Orderings m) (x : (plain m J).cube.H S a) :
    (inputS J τ).onH S a ((liftOne m J).onH S a x) = (liftOne m J).onH S a x := by
  obtain ⟨z,rfl⟩ := (plain m J).cube.cl_surjective S a x
  rw [Cube.Hom.onH_cl,Cube.Hom.onH_cl]
  exact congrArg _ (Subtype.ext (inputS_loc_liftOne J S (a+1) τ z.val))

lemma liftOne_onH_atOne (x : (twist m J).cube.H S a) :
    (liftOne m J).onH S a ((atOne m J).onH S a x) =
      (algebraMap (TestPoly n m) (Localization S) (weigh n m)) •
        ∑ τ, (inputS J τ).onH S a x := by
  obtain ⟨z,rfl⟩ := (twist m J).cube.cl_surjective S a x
  simp only [Cube.Hom.onH_cl, ← map_sum, ← map_smul]
  congr 1
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower,Submodule.coe_sum]
  exact liftOne_loc_atOne J S (a+1) z.val

theorem liftOne_onH_atOne_fixed (x : (twist m J).cube.H S a)
    (hx : ∀ τ, (inputS J τ).onH S a x = x) :
    (liftOne m J).onH S a ((atOne m J).onH S a x) = x := by
  rw [liftOne_onH_atOne]
  simp only [hx,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul (Localization S),smul_smul]
  rw [← map_natCast (algebraMap (TestPoly n m) (Localization S)),← map_mul,
    weigh_mul,map_one,one_smul]

theorem vanish_iff :
    (∀ x : (twist m J).cube.H S a, (∀ τ, (inputS J τ).onH S a x = x) → x = 0) ↔
      Function.Exact ((plain m J).cube.delta S a) ((plain m J).cube.delta S (a+1)) := by
  rw [Cube.exact_iff]
  constructor
  · intro h
    have hh (x : (plain m J).cube.H S a) : x = 0 := by
      have hi := h _ (fun τ => inputS_onH_liftOne J S a τ x)
      exact (atOne_onH_liftOne J S a x).symm.trans
        ((congrArg ((atOne m J).onH S a) hi).trans (map_zero _))
    exact ⟨fun x y => (hh x).trans (hh y).symm⟩
  · intro h x hx
    rw [← liftOne_onH_atOne_fixed J S a x hx,h.elim ((atOne m J).onH S a x) 0,map_zero]

end IsoComm.V19.Hilb
