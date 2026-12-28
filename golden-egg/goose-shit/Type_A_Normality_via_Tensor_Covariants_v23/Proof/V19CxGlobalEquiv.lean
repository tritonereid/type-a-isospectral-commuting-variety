import Proof.V19CxOpGlobal
import Proof.V19CxGlue

/-!
# The degree-zero cohomology of both Hilbert transforms
-/

noncomputable section
namespace IsoComm.V19.Hilb.Incidence
open Cx
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {i : Fin n}

open Cech Compress Curve

variable (m : ℕ) (J : Finset (Fin n))

def polynomialSections : supportIdeal m J →ₗ[R n m] globs (plain m J) where
  toFun p := ⟨embed n m p.val,global_plain.mpr ⟨p.val,p.property,rfl⟩⟩
  map_add' p q := Subtype.ext (map_add _ _ _)
  map_smul' r p := Subtype.ext (by
    change embed n m (r*p.val) = r • embed n m p.val
    rw [map_mul,Algebra.smul_def])

def operatorSections : (Orderings m → supportIdeal m J) →ₗ[R n m] globs (twist m J) where
  toFun p := ⟨fun σ => embed n m (p σ).val,
    global_twist.mpr fun σ => ⟨(p σ).val,(p σ).property,rfl⟩⟩
  map_add' p q := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' r p := Subtype.ext (by
    funext σ
    change embed n m (r*(p σ).val) = r • embed n m (p σ).val
    rw [map_mul,Algebra.smul_def])

theorem polynomialSections_bij : Function.Bijective (polynomialSections m J) := by
  constructor
  · exact fun _ _ h => Subtype.ext (embed_inj n m (congrArg Subtype.val h))
  · intro x
    obtain ⟨p,hp,he⟩ := global_plain.mp x.property
    exact ⟨⟨p,hp⟩,Subtype.ext he⟩

theorem operatorSections_bij : Function.Bijective (operatorSections m J) := by
  constructor
  · intro p q h
    funext σ
    apply Subtype.ext
    apply embed_inj n m
    exact congrFun (congrArg Subtype.val h) σ
  · intro x
    choose p hp he using global_twist.mp x.property
    exact ⟨fun σ => ⟨p σ,hp σ⟩,Subtype.ext (funext he)⟩

def plainH0 : supportIdeal m J ≃ₗ[R n m] LinearMap.ker ((plain m J).cube.d 1) :=
  (LinearEquiv.ofBijective _ (polynomialSections_bij m J)).trans
    (glue (plain m J) (K n m) (xindex n m))

def twistH0 : (Orderings m → supportIdeal m J) ≃ₗ[R n m]
    LinearMap.ker ((twist m J).cube.d 1) :=
  (LinearEquiv.ofBijective _ (operatorSections_bij m J)).trans
    (glue (twist m J) (K n m) (xindex n m))

lemma plainH0_val (p : supportIdeal m J) (E : Cell (count n m) 1) :
    ((plainH0 m J p).val E : (plain m J).part E.val).val = embed n m p.val := rfl

lemma twistH0_val (p : Orderings m → supportIdeal m J) (E : Cell (count n m) 1) (σ : Orderings m) :
    ((twistH0 m J p).val E : (twist m J).part E.val).val σ = embed n m (p σ).val := rfl

@[simp] theorem support_empty (n m : ℕ) :
    supportIdeal m (∅ : Finset (Fin n)) = ⊤ := by simp [supportIdeal]

end IsoComm.V19.Hilb.Incidence
