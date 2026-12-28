import Proof.V19TestDepth
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Depth and finite locally free factors

On an affine intersection a finite locally free sheaf corresponds to
a finite projective module. Dual coordinates split its tensor product
off a finite sum. The two commuting scalar rings allow one ring for
the base of the correspondence and a different one for the target.
-/

noncomputable section
namespace IsoComm.V19.Hyper
open TensorProduct

variable {R A M E : Type} [CommRing R] [CommRing A]
    [AddCommGroup M] [Module R M] [Module A M] [SMulCommClass A R M]
    [AddCommGroup E] [Module A E]

def contract (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [Module A M] [SMulCommClass A R M] (f : E →ₗ[A] A) :
    M ⊗[A] E →ₗ[R] M where
  toFun x := (TensorProduct.rid A M) (TensorProduct.map LinearMap.id f x)
  map_add' _ _ := by rw [map_add,map_add]
  map_smul' a x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [smul_add,map_add,hx,hy,RingHom.id_apply]
    | tmul x y => simp only [smul_tmul',map_tmul,LinearMap.id_apply,TensorProduct.rid_tmul,
        RingHom.id_apply,smul_comm (f y) a]

def insert (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [Module A M] [SMulCommClass A R M] (y : E) : M →ₗ[R] M ⊗[A] E where
  toFun x := x ⊗ₜ[A] y
  map_add' _ _ := add_tmul _ _ _
  map_smul' a x := (smul_tmul' a x y).symm

lemma split_tensor [Module.Finite A E] [Module.Projective A E]
    (P : Ideal R) [P.IsPrime] (N : ModuleCat.{0} (Localization.AtPrime P)) :
    N.depth (loc P M) ≤ N.depth (loc P (M ⊗[A] E)) := by
  obtain ⟨d,f,g,_,_,h⟩ := Module.Finite.exists_comp_eq_id_of_projective A E
  let u (i : Fin d) := (LinearMap.proj i).comp g
  let v (i : Fin d) := f (Pi.single i 1)
  have he (y : E) : ∑ i, u i y • v i = y := by
    simp only [v,← map_smul,← map_sum]
    have h' : ∑ i, u i y • Pi.single i (1 : A) = g y := by
      ext j
      simp [u,Finset.sum_apply,Pi.single_apply]
    rw [h',← LinearMap.comp_apply,h,LinearMap.id_apply]
  let p (i : Fin d) := contract R M (u i)
  let q (i : Fin d) := insert (A:=A) R M (v i)
  have hs : ∑ i, (q i).comp (p i) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      rw [LinearMap.sum_apply]
      simp only [q,p,contract,insert,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,
        map_tmul,LinearMap.id_apply,TensorProduct.rid_tmul]
      conv_rhs => rw [← he y,tmul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_tmul .. 
  refine split_depth N (N:=fun _ : Fin d => LocalizedModule.AtPrime P M)
    (fun i => LocalizedModule.map P.primeCompl (p i))
    (fun i => LocalizedModule.map P.primeCompl (q i)) ?_ (fun _ => le_rfl)
  simp only [Depth.localize_comp,← map_sum,hs,LocalizedModule.map_id]

end IsoComm.V19.Hyper

