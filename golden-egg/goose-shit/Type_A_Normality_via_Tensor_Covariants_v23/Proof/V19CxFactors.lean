import Proof.V19CxWords

/-!
# Separating free and active plane-coordinate polynomials
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

open Cov

def forgetVar (n : ℕ) (D : Finset (Fin m)) : CoordIndex n m → Free n D
  | .inl i => C (X i)
  | .inr (.inl k) => if hk : k ∈ Dᶜ then X (.inl ⟨k,hk⟩) else 0
  | .inr (.inr k) => if hk : k ∈ Dᶜ then X (.inr ⟨k,hk⟩) else 0

def forget (n : ℕ) (D : Finset (Fin m)) : TestPoly n m →+* Free n D :=
  eval₂Hom (C.comp C) (forgetVar n D)

lemma forget_base (D : Finset (Fin m)) (f : Coeff n) :
    forget n D (rename Sum.inl f) = C f := by
  induction f using MvPolynomial.induction_on with
  | C z => rw [rename_C,forget,eval₂Hom_C]; rfl
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X f i hf => rw [map_mul,map_mul,rename_X,hf,map_mul,forget,eval₂Hom_X']; rfl

lemma forget_incl (f : Free n D) : forget n D (incl n D f) = f := by
  induction f using MvPolynomial.induction_on with
  | C z => rw [incl_C,forget_base]
  | add f g hf hg => rw [map_add,map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,incl_X,forget,eval₂Hom_X']
    cases i with
    | inl i => simp [forgetVar,i.property]
    | inr i => simp [forgetVar,i.property]

theorem incl_injective (n : ℕ) (D : Finset (Fin m)) : Function.Injective (incl n D) :=
  Function.LeftInverse.injective (forget_incl (n := n) (D := D))

lemma ev_base (c : Labels n m) (f : Coeff n) :
    ev c (rename Sum.inl f) = rename Sum.inl f := by
  rw [ev,rename_rename]
  rfl

lemma ev_incl {c : Labels n m} (hc : Valid D c) (f : Free n D) :
    ev c (incl n D f) = incl n D f := by
  induction f using MvPolynomial.induction_on with
  | C z => rw [incl_C,ev_base]
  | add f g hf hg => rw [map_add,map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,incl_X,ev_X]
    cases i with
    | inl i => simp [repl,hc.free _ (Finset.mem_compl.mp i.property),varX]
    | inr i => simp [repl,hc.free _ (Finset.mem_compl.mp i.property),varY]

def active (D : Finset (Fin m)) (i : Fin D.card) : Fin m := outputs D (.inl i)

def live (n : ℕ) (D : Finset (Fin m)) : TestPoly n D.card →ₐ[ℂ] TestPoly n m :=
  rename (Sum.map id (Sum.map (active D) (active D)))

lemma ev_live (r : Word n D.card) (H : TestPoly n D.card) :
    ev (outputWord D r) (live n D H) = incl n D (C (pull r H)) := by
  rw [incl_C,live,ev,pull,rename_rename,rename_rename]
  congr 2
  funext i
  rcases i with (i|k|k)
  · rfl
  · simp [repl,active,varX]
  · simp [repl,active,varY]

lemma factor_var (D : Finset (Fin m)) (i : CoordIndex n m) :
    ∃ (f : Free n D) (H : TestPoly n D.card), X i = incl n D f * live n D H := by
  rcases i with (i|k|k)
  · exact ⟨1,X (.inl i),by simp [live]⟩
  · obtain ⟨j,rfl⟩ := (outputs D).surjective k
    cases j with
    | inl j => exact ⟨1,X (.inr (.inl j)),by simp [live,active]⟩
    | inr j => exact ⟨X (.inl j),1,by simp⟩
  · obtain ⟨j,rfl⟩ := (outputs D).surjective k
    cases j with
    | inl j => exact ⟨1,X (.inr (.inr j)),by simp [live,active]⟩
    | inr j => exact ⟨X (.inr j),1,by simp⟩

theorem factor_induction (D : Finset (Fin m)) {P : TestPoly n m → Prop}
    (base : ∀ (f : Free n D) (H : TestPoly n D.card), P (incl n D f * live n D H))
    (add : ∀ A B, P A → P B → P (A+B)) (A : TestPoly n m) : P A := by
  suffices ∀ (f : Free n D) (H : TestPoly n D.card), P (A * (incl n D f * live n D H)) by
    simpa using this 1 1
  induction A using MvPolynomial.induction_on with
  | C z =>
    intro f H
    rw [mul_left_comm,← show live n D (C z) = C z from rename_C _ _,← map_mul]
    exact base _ _
  | add A B hA hB =>
    intro f H
    rw [add_mul]
    exact add _ _ (hA _ _) (hB _ _)
  | mul_X A i hA =>
    intro f H
    obtain ⟨g,K,e⟩ := factor_var D i
    rw [e,mul_assoc,mul_mul_mul_comm (incl n D g),← map_mul,← map_mul]
    exact hA _ _

/-- A single tensor summand, with a free-variable coefficient. -/
def decorated (e : Choice D) (σ : Orderings D.card) (f : Free n D) (H : TestPoly n D.card) :
    Raw n m := Pi.single (complete e σ) (incl n D f * live n D H)

theorem decorated_induction (D : Finset (Fin m)) {P : Raw n m → Prop}
    (base : ∀ (e : Choice D) (σ : Orderings D.card) (f : Free n D) (H : TestPoly n D.card),
      P (decorated e σ f H))
    (zero : P 0) (add : ∀ F G, P F → P G → P (F+G)) (F : Raw n m) : P F := by
  have hs (π : Orderings m) (A : TestPoly n m) : P (Pi.single π A) := by
    obtain ⟨e,σ,rfl⟩ := complete_surjective D π
    refine factor_induction D (P := fun A => P (Pi.single (complete e σ) A)) (base e σ) ?_ A
    intro A B hA hB
    rw [Pi.single_add]
    exact add _ _ hA hB
  have hu : ∀ T : Finset (Orderings m), P (∑ π ∈ T, Pi.single π (F π)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using zero
    | @insert π T h ih =>
      rw [Finset.sum_insert h]
      exact add _ _ (hs _ _) ih
  have hsum : (∑ π, Pi.single π (F π)) = F := by
    funext π
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← hsum]
  exact hu _

end IsoComm.V19.Cx
