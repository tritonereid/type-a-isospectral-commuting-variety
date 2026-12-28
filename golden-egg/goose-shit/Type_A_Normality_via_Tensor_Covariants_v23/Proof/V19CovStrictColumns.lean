import Proof.V19CovStrictOrbit

/-!
# Rigidity of the cyclic frame

The operators and the cyclic vector generate the monomial columns.
Their distinguished columns are the standard basis vectors. A connection
fixing the frame therefore annihilates each monomial coordinate.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Strict
open Matrix Module LinearMap Interpolation
open scoped Classical
variable {n m : ℕ} {S : Finset (Fin (count n m))} (a : ↥S) (c : ℂ)
variable {k L : Type*} [Field k] [Field L] [Algebra k L] (f : U S →+* L)

set_option synthInstance.maxHeartbeats 100000 in
lemma tilted_apply (z : Fin m → U S) :
    act f (tiltedMat a c) (f ∘ z) -
        f (inc S (MvPolynomial.C c)) • act f (monMat a 0 1) (f ∘ z) =
      act f (monMat a 1 0) (f ∘ z) := by
  rw [act_apply,act_apply,act_apply,tiltedMat,add_mulVec,smul_mulVec]
  funext i
  simp only [Pi.sub_apply,Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [map_add,map_mul,add_sub_cancel_right]

lemma columns (Q : (Fin m → L) → Prop) (h₀ : Q (f ∘ coeff a 0 0))
    (hs : ∀ x y, Q x → Q y → Q (x - f (inc S (MvPolynomial.C c)) • y))
    (hx : ∀ z, Q z → Q (act f (tiltedMat a c) z))
    (hy : ∀ z, Q z → Q (act f (monMat a 0 1) z)) :
    ∀ p q, Q (f ∘ coeff a p q) := by
  intro p q
  induction p with
  | zero =>
    induction q with
    | zero => exact h₀
    | succ q ih =>
      simpa only [act_apply,values_mul,Nat.one_add] using hy _ ih
  | succ p ih =>
    have h := hs _ _ (hx _ ih) (hy _ ih)
    rwa [tilted_apply,act_apply,values_mul,Nat.one_add,Nat.zero_add] at h

lemma cyclic : CyclicPair (act f (tiltedMat a c)) (act f (monMat a 0 1))
    (f ∘ coeff a 0 0) := by
  intro W hx hy hv
  have h := columns a c f (· ∈ W) hv (fun _ _ hx hy =>
    W.sub_mem hx (W.smul_mem _ hy)) hx hy
  apply top_unique
  rw [← (Pi.basisFun L (Fin m)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  rw [Pi.basisFun_apply,← pre_single f,← coeff_box a j]
  exact h _ _

variable {D : Derivation k L L} {u : (Fin m → L) →+ (Fin m → L)}

lemma entry_derivation (hu : Connection D u) (hb : ∀ i, u (Pi.single i 1) = 0)
    (z : Fin m → L) : u z = fun i => D (z i) := by
  let b := Pi.basisFun L (Fin m)
  have he (i : Fin m) : u (b i) = 0 := by rw [show b i = _ from Pi.basisFun_apply L _ i,hb]
  unfold Connection at hu
  conv_lhs => rw [← b.sum_repr z]
  rw [map_sum]
  simp only [hu,he,smul_zero,zero_add]
  simpa only [b,Pi.basisFun_repr] using b.sum_repr (fun i => D (z i))

lemma fixed_columns (hu : Connection D u) (hc : D (f (inc S (MvPolynomial.C c))) = 0)
    (hx : ∀ z, u (act f (tiltedMat a c) z) = act f (tiltedMat a c) (u z))
    (hy : ∀ z, u (act f (monMat a 0 1) z) = act f (monMat a 0 1) (u z))
    (hv : u (f ∘ coeff a 0 0) = 0) :
    ∀ p q j, D (f (coeff a p q j)) = 0 := by
  have h := columns a c f (fun z => u z = 0) hv
    (fun x y hx hy => by rw [map_sub,hu,hc,hx,hy,zero_smul,smul_zero,add_zero,sub_zero])
    (fun z h => by rw [hx,h,map_zero]) (fun z h => by rw [hy,h,map_zero])
  have hb (i : Fin m) : u (Pi.single i 1) = 0 := by
    rw [← pre_single f,← coeff_box a i]
    exact h _ _
  intro p q j
  have he := h p q
  rw [entry_derivation hu hb] at he
  exact congrFun he j

end IsoComm.V19.Hilb.Strict
