import Proof.V19CovPuncForget

/-!
# The reduced ordered fibre represents the profile functor

This equivalence is over the ground field of the chosen ordered
configuration. All geometric extensions and reduced test algebras are
allowed.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open Hilb.Frame Hilb.Smooth Cx Coloring
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {n m : ℕ} {k T B ι : Type}
    [Field k] [Algebra ℂ k] [CommRing T] [Algebra k T] [IsReduced T]
    [CommRing B] [Algebra k B] [IsReduced B]
    [Fintype ι] {c : ι → Fin 2 → k} {v : Fin m → ι}
    (u : R n m →ₐ[ℂ] k) (hc : Function.Injective c) (hs : Function.Surjective v)
    (hv : ∀ j, c (v j) = tuple u j)

def fibreEquiv (hc : Function.Injective c) (hs : Function.Surjective v)
    (hv : ∀ j, c (v j) = tuple u j) (T : Type) [CommRing T] [Algebra k T] [IsReduced T] :
    Test (reduced u) T ≃ Fibre T c (multiplicities v) :=
  letI : Algebra ℂ T := ((algebraMap k T).comp (algebraMap ℂ k)).toAlgebra
  letI : IsScalarTower ℂ k T := .of_algebraMap_eq fun _ => rfl
  (forgetEquiv u T).trans (aboveEquiv T u hc hs hv)

lemma fibre_natural (F : Test (reduced u) T) (f : T →ₐ[k] B) :
    fibreEquiv u hc hs hv B (restrict F f) =
      onFibre f hc (fibreEquiv u hc hs hv T F) := by
  let : Algebra ℂ T := ((algebraMap k T).comp (algebraMap ℂ k)).toAlgebra
  let : IsScalarTower ℂ k T := .of_algebraMap_eq fun _ => rfl
  let : Algebra ℂ B := ((algebraMap k B).comp (algebraMap ℂ k)).toAlgebra
  let : IsScalarTower ℂ k B := .of_algebraMap_eq fun _ => rfl
  exact above_natural u hc hs hv _ _ f (forget_natural u F f)

def constant (p : Fin 2 → k) (r : ℕ) : R 0 r →ₐ[ℂ] k :=
  MvPolynomial.aeval (Sum.elim (fun _ => 0) (Sum.elim (fun _ => p 0) (fun _ => p 1)))

lemma tuple_constant (p : Fin 2 → k) (r : ℕ) (j : Fin r) :
    (fun _ : Unit => p) ((fun _ : Fin r => ()) j) = tuple (constant p r) j := by
  rw [tuple,constant,px,py,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
  funext i
  fin_cases i <;> rfl

lemma single_surj {r : ℕ} (hr : 0 < r) :
    Function.Surjective (fun _ : Fin r => ()) := fun _ => ⟨⟨0,hr⟩,rfl⟩

omit [Field k] [Algebra ℂ k] in
lemma single_inj (p : Fin 2 → k) : Function.Injective (fun _ : Unit => p) :=
  fun _ _ _ => Subsingleton.elim _ _

omit [Algebra ℂ k] [IsReduced T] in
lemma single_profile (p : Fin 2 → k) (r : ℕ) (I : Ideal (Plane T)) :
    profile (fun _ : Unit => p) (multiplicities (fun _ : Fin r => ())) I ↔ block p r I := by
  have hr : multiplicities (fun _ : Fin r => ()) () = r := by simp [multiplicities]
  constructor
  · intro h
    have e := detach (single_inj p) h ()
    have w := assemble h.2.1.2
    rw [iInf_const] at w
    rw [hr,w] at e
    exact e
  · intro h
    have e : ∀ i : Unit, block p (multiplicities (fun _ : Fin r => ()) i) I := by
      rintro ⟨⟩
      rw [hr]
      exact h
    have a := attach (single_inj p) (w:=fun _ => I) (d:=multiplicities (fun _ : Fin r => ())) e
    rw [iInf_const] at a
    exact a

end IsoComm.V19.Hilb.Punctual
