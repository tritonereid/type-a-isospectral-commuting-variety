import Proof.V19CxLemma44
import Proof.V19CovEval
import Proof.V19DepthPi

/-!
# Single-slot and simultaneous polynomial stability in Definition 4.9

The common z-variables act as scalars. Stability under h(qⱼ), one j at
a time, therefore suffices for stability under the entire polynomial ring.
-/

noncomputable section
namespace IsoComm.V23
open Coloring V19 V19.Cx MvPolynomial
variable {n m : ℕ} (P : Ideal (TestPoly n m)) [P.IsPrime] (d : ℕ)

def Stable (M : Submodule (Loc P) (stalkTerm P d)) : Prop :=
  (∀ τ x, x ∈ M → stalkS P d τ x ∈ M) ∧
  (∀ (j : Fin m) (h : Plane) x, x ∈ M → stalkQ P d (Evaluation.slot j h) x ∈ M)

lemma stalkQ_add (f g : TestPoly n m) (x : stalkTerm P d) :
    stalkQ P d (f+g) x = stalkQ P d f x + stalkQ P d g x := by
  have h : termQ d (f+g) = termQ d f + termQ d g :=
    LinearMap.ext fun y => funext fun D => actQ_add f g (y D)
  change LocalizedModule.map P.primeCompl (termQ d (f+g)) x = _
  rw [h,map_add]
  rfl

lemma stalkQ_mul (f g : TestPoly n m) (x : stalkTerm P d) :
    stalkQ P d (f*g) x = stalkQ P d f (stalkQ P d g x) := by
  have h : termQ d (f*g) = (termQ d f).comp (termQ d g) :=
    LinearMap.ext fun y => funext fun D => actQ_mul f g (y D)
  change LocalizedModule.map P.primeCompl (termQ d (f*g)) x = _
  rw [h,← Depth.localize_comp]
  rfl

lemma stalkQ_scalar (f : TestPoly n m) (hf : ∀ σ, qPoly σ f = f) (x : stalkTerm P d) :
    stalkQ P d f x = f • x := by
  have h : termQ d f = f • LinearMap.id (M := term n m d) (R := TestPoly n m) := by
    refine LinearMap.ext fun y => funext fun D => ?_
    change actQ D.val f (y D) = f • y D
    obtain ⟨F,he⟩ := pack_surjective n D.val (y D)
    rw [← he,actQ_pack]
    refine Eq.trans ?_ ((pack n D.val).map_smul f F)
    exact congrArg (pack n D.val) (funext fun σ => by rw [rawQ_apply,hf];rfl)
  change LocalizedModule.map P.primeCompl (termQ d f) x = _
  rw [h,map_smul,LocalizedModule.map_id]
  rfl

set_option maxHeartbeats 500000 in
lemma stable_iff (M : Submodule (Loc P) (stalkTerm P d)) :
    Stable P d M ↔ Cx.Stable P (stalkS P d) (stalkQ P d) M := by
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,fun j g => h.2 (Evaluation.slot j g)⟩⟩
  have hc (f : TestPoly n m) (hf : ∀ σ, qPoly σ f = f)
      (x : stalkTerm P d) (hx : x ∈ M) : stalkQ P d f x ∈ M := by
    rw [stalkQ_scalar P d f hf,← IsScalarTower.algebraMap_smul (Loc P)]
    exact M.smul_mem _ hx
  have hv (i : CoordIndex n m) (x : stalkTerm P d) (hx : x ∈ M) :
      stalkQ P d (X i) x ∈ M := by
    rcases i with i|(j|j)
    · exact hc (X (.inl i)) (fun σ => by simp [qPoly,repl]) x hx
    · have he : Evaluation.slot (n := n) j (X false) = X (.inr (.inl j)) := by
        simp [Evaluation.slot,FFT.index]
      rw [← he]
      exact h.2 j _ x hx
    · have he : Evaluation.slot (n := n) j (X true) = X (.inr (.inr j)) := by
        simp [Evaluation.slot,FFT.index]
      rw [← he]
      exact h.2 j _ x hx
  intro f
  induction f using MvPolynomial.induction_on with
  | C c => exact hc (MvPolynomial.C c) (fun σ => by simp [qPoly])
  | add f g hf hg =>
    intro x hx
    rw [stalkQ_add]
    exact M.add_mem (hf x hx) (hg x hx)
  | mul_X f i hf =>
    intro x hx
    rw [stalkQ_mul]
    exact hf _ (hv i x hx)

end IsoComm.V23
