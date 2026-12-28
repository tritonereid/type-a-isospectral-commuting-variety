import Proof.V24TautInter
import Proof.V24TautQuot
import Proof.V19CxSwap
import Proof.V19CxFlabbyCube

/-!
# The simultaneous marked family

The maps on a determinant chart are pullback of polynomials, restriction
to more incidence conditions and restriction to a smaller open chart.
Their compatibility holds on representatives without any change of basis.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 130000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}

open Quotients

abbrev chartHom (S : Finset (Fin (count m n))) : R n m →+* U S :=
  (inc S).comp (switch n m).toRingHom

abbrev Mark (S : Finset (Fin (count m n))) (D : Finset (Fin m)) :
    ModuleCat.{0} (R n m) := M (chartHom S) (incidence S D)

abbrev mk (D : Finset (Fin m)) : U S →+ Mark S D :=
  pack (chartHom S) (incidence S D)

lemma mk_surj (S : Finset (Fin (count m n))) (D : Finset (Fin m)) :
    Function.Surjective (mk (S := S) D) := surj _ _

lemma mk_zero (x : U S) : mk D x = 0 ↔ x ∈ incidence S D := eq_zero _

lemma smk (p : R n m) (x : U S) : p • mk D x = mk D (inc S (exchange n m p) * x) := rfl

def restrictD (S : Finset (Fin (count m n))) (h : D ⊆ E) :
    Mark S D →ₗ[R n m] Mark S E :=
  pass (chartHom S) (chartHom S) (RingHom.id _) (fun _ => rfl) (mono S h)

def restrictS (h : S ⊆ T) (D : Finset (Fin m)) :
    Mark S D →ₗ[R n m] Mark T D :=
  pass (chartHom S) (chartHom T) (incU h) (fun _ => rfl) (fun _ hx => res h hx)

@[simp] lemma restrictD_mk (h : D ⊆ E) (x : U S) :
    restrictD S h (mk D x) = mk E x := rfl

@[simp] lemma restrictS_mk (h : S ⊆ T) (x : U S) :
    restrictS h D (mk D x) = mk D (incU h x) := rfl

lemma commute (h : S ⊆ T) (d : D ⊆ E) (x : Mark S D) :
    restrictS h E (restrictD S d x) = restrictD T d (restrictS h D x) := by
  obtain ⟨x,rfl⟩ := mk_surj S D x
  rfl

def graphPull (S : Finset (Fin (count m n))) (D : Finset (Fin m)) :
    PolyFace n D →ₗ[R n m] Mark S D :=
  pull (chartHom S) (fun x hx => (comap_inc S x).mpr hx)

@[simp] lemma graphPull_mk (S : Finset (Fin (count m n))) (D : Finset (Fin m))
    (p : R n m) : graphPull S D (polyPack n D p) = mk D (inc S (exchange n m p)) := rfl

theorem graphPull_injective (S : Finset (Fin (count m n))) (D : Finset (Fin m)) :
    Function.Injective (graphPull S D) :=
  pull_injective _ (fun x => (comap_inc S x).mp)

theorem graphPull_restrictD (S : Finset (Fin (count m n))) (h : D ⊆ E)
    (x : PolyFace n D) :
    restrictD S h (graphPull S D x) = graphPull S E (polyMap n h x) := by
  obtain ⟨x,rfl⟩ := polyPack_surjective _ _ x
  rfl

theorem graphPull_restrictS (h : S ⊆ T) (x : PolyFace n D) :
    restrictS h D (graphPull S D x) = graphPull T D x := by
  obtain ⟨x,rfl⟩ := polyPack_surjective _ _ x
  rfl

/-- Change in which marks are active. -/
def row (S : Finset (Fin (count m n))) : Cube (R n m) m where
  obj := fun D => Mark S D
  map h := restrictD S h
  refl := by
    intro D x
    obtain ⟨x,rfl⟩ := mk_surj S D x
    rfl
  trans := by
    intro D E F h h' x
    obtain ⟨x,rfl⟩ := mk_surj S D x
    rfl

/-- Restriction to the ordered determinant charts. -/
def column (n : ℕ) (D : Finset (Fin m)) : Cube (R n m) (count m n) where
  obj := fun S => Mark S D
  map h := restrictS h D
  refl := by
    intro S x
    obtain ⟨x,rfl⟩ := mk_surj S D x
    rfl
  trans := by
    intro S T W h h' x
    obtain ⟨x,rfl⟩ := mk_surj S D x
    rfl

end IsoComm.V23.Taut
