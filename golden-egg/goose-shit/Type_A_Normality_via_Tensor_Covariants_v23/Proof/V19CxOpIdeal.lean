import Proof.V19Bundle

/-!
# Regular operators as maps from the ordered algebra to an ideal
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

variable {J : Finset (Fin n)}

abbrev IdealHom (S : Finset (Fin (count n m))) (J : Finset (Fin n)) :=
  U S →ₗ[base n m S] idealProduct S J

def asValued (f : IdealHom S J) : {g : HomToField S // valued J g} :=
  ⟨{ toFun x := (f x).val.val
     map_add' x y := by rw [map_add]; rfl
     map_smul' r x := by rw [map_smul]; rfl },
    fun x => ⟨_,(f x).property,rfl⟩⟩

theorem asValued_bij (S : Finset (Fin (count n m))) (J : Finset (Fin n)) :
    Function.Bijective (asValued (S:=S) (J:=J)) := by
  constructor
  · intro f g h
    apply LinearMap.ext
    intro x
    exact Subtype.ext (Subtype.ext (congrArg (fun z => z.val x) h))
  rintro ⟨g,hg⟩
  let u (x : U S) : U S := ⟨g x,reg_section (hg x)⟩
  let f : IdealHom S J :=
    { toFun x := ⟨u x,(in_ideal (u x)).mp (hg x)⟩
      map_add' x y := Subtype.ext (Subtype.ext (map_add g x y))
      map_smul' r x := Subtype.ext (Subtype.ext (map_smul g r x)) }
  exact ⟨f,Subtype.ext (LinearMap.ext fun _ => rfl)⟩

def realize (S : Finset (Fin (count n m))) (J : Finset (Fin n)) :
    IdealHom S J ≃ operators S J :=
  (Equiv.ofBijective asValued (asValued_bij S J)).trans (operatorEquiv S J).symm

lemma realize_apply (f : IdealHom S J) (x : U S) :
    applyOp (realize S J f).val x.val = (f x).val.val :=
  congrArg (fun z => z.val x) ((operatorEquiv S J).apply_symm_apply (asValued f))

lemma operators_ext {F G : operators S J}
    (h : ∀ p, applyOp F.val (embed n m p) = applyOp G.val (embed n m p)) : F = G :=
  Subtype.ext (op_ext h)

lemma realize_add (f g : IdealHom S J) : realize S J (f+g) = realize S J f + realize S J g := by
  apply operators_ext
  intro p
  let x := onChart S p
  change applyOp _ x.val = moment x.val ((realize S J f).val + (realize S J g).val)
  rw [map_add (moment x.val),moment_apply,moment_apply,realize_apply,realize_apply,realize_apply]
  rfl

end IsoComm.V19.Hilb.External

