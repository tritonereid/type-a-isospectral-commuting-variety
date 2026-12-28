import Proof.V23KoszulCyclic

/-!
# Degree zero of the invariant complex is the diagonal quotient

The two inverse maps are induced by evaluation and by the class of the
tensor of a normalized functional with the unit, respectively. Evaluation
is independent of the chosen functional.
-/

noncomputable section
namespace IsoComm.V23.Koszul
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (D : Type) [CommRing D] {P Q k G ι : Type}
  [CommRing P] [Algebra D P] [CommRing Q] [Algebra D Q]
  [CommRing k] [Algebra k P] [Algebra k Q] [Group G]
  (X : MvPolynomial ι k →ₐ[k] P) (Y : MvPolynomial ι k →ₐ[k] Q)
  (ρ : G →* (P ≃ₐ[D] P)) (τ : G →* (Q ≃ₐ[D] Q))
  [MulAction G ι] [Fintype ι] [DecidableEq ι]
  (hρ : ∀ (g : G) (i : ι), ρ g (X (MvPolynomial.X i)) = X (MvPolynomial.X (g • i)))
  (hτ : ∀ (g : G) (i : ι), τ g (Y (MvPolynomial.X i)) = Y (MvPolynomial.X (g • i)))
  [Fintype G] [Invertible (Fintype.card G : D)]

def ofPure (l : Module.Dual D P) (q : Q) : invariantH D X Y ρ τ hρ hτ :=
  generator (coeffAction ρ τ) (delta D X Y) (equivariant_delta X Y ρ τ hρ hτ) (l ⊗ₜ[D] q)

lemma invariantEquiv_natural {N W : Type} [AddCommGroup N] [Module D N]
    [AddCommGroup W] [Module D W] (f : invariantH D X Y ρ τ hρ hτ →ₗ[D] N) (g : N →ₗ[D] W)
    (q : Q) (l : Module.Dual D P) :
    (invariantEquiv D X Y ρ τ hρ hτ W (g.comp f)).val q l =
      g ((invariantEquiv D X Y ρ τ hρ hτ N f).val q l) := rfl

variable [Algebra k D] [IsScalarTower k D P] [IsScalarTower k D Q]
  (hY : Submodule.span D (Set.range Y) = ⊤)
  (hP : ∀ p : P, ∃ a : D, ∑ g : G, ρ g p = algebraMap D P a)
  (L : Module.Dual D P) (hL : L 1 = 1)

/-- The diagonal evaluation, constructed before the proof of injectivity. -/
def toDiagonal : invariantH D X Y ρ τ hρ hτ →ₗ[D] D ⧸ relationIdeal D X Y :=
  (invariantEquiv D X Y ρ τ hρ hτ _).symm (universalPairing D X Y ρ τ hρ hτ hY)

lemma toDiagonal_pure (l : Module.Dual D P) (p : MvPolynomial ι k) :
    toDiagonal D X Y ρ τ hρ hτ hY (ofPure D X Y ρ τ hρ hτ l (Y p)) =
      Ideal.Quotient.mk (relationIdeal D X Y) (l (X p)) := by
  change (invariantEquiv D X Y ρ τ hρ hτ _ (toDiagonal D X Y ρ τ hρ hτ hY)).val (Y p) l = _
  rw [toDiagonal,LinearEquiv.apply_symm_apply]
  exact descended_apply D X Y hY p l

include hL in
lemma toDiagonal_unit :
    toDiagonal D X Y ρ τ hρ hτ hY (ofPure D X Y ρ τ hρ hτ L 1) = 1 := by
  simpa only [map_one,hL] using toDiagonal_pure D X Y ρ τ hρ hτ hY L 1

include hP hL in
lemma ofPure_eq (l : Module.Dual D P) (p : MvPolynomial ι k) :
    ofPure D X Y ρ τ hρ hτ l (Y p) = l (X p) • ofPure D X Y ρ τ hρ hτ L 1 :=
  compatible_polynomial D X Y ρ τ hP L hL
    (invariantEquiv D X Y ρ τ hρ hτ _ (LinearMap.id (M := invariantH D X Y ρ τ hρ hτ))) p l

/-- The inverse factors through the ideal of all relations. -/
def fromDiagonal : (D ⧸ relationIdeal D X Y) →ₗ[D] invariantH D X Y ρ τ hρ hτ :=
  (relationIdeal D X Y).liftQ
    (LinearMap.toSpanSingleton D _ (ofPure D X Y ρ τ hρ hτ L 1))
    (compatible_relations D X Y ρ τ hP L hL (invariantEquiv D X Y ρ τ hρ hτ _ LinearMap.id))

lemma fromDiagonal_mk (a : D) :
    fromDiagonal D X Y ρ τ hρ hτ hP L hL (Ideal.Quotient.mk (relationIdeal D X Y) a) =
      a • ofPure D X Y ρ τ hρ hτ L 1 := rfl

lemma fromDiagonal_unit : fromDiagonal D X Y ρ τ hρ hτ hP L hL 1 =
    ofPure D X Y ρ τ hρ hτ L 1 := by
  simpa only [map_one,one_smul] using fromDiagonal_mk D X Y ρ τ hρ hτ hP L hL 1

lemma from_to :
    (fromDiagonal D X Y ρ τ hρ hτ hP L hL).comp (toDiagonal D X Y ρ τ hρ hτ hY) =
      LinearMap.id := by
  apply (invariantEquiv D X Y ρ τ hρ hτ _).injective
  refine compatible_ext D X Y ρ τ hP L hL _ hY _ ?_
  change fromDiagonal D X Y ρ τ hρ hτ hP L hL
    (toDiagonal D X Y ρ τ hρ hτ hY (ofPure D X Y ρ τ hρ hτ L 1)) =
      ofPure D X Y ρ τ hρ hτ L 1
  rw [toDiagonal_unit D X Y ρ τ hρ hτ hY L hL,fromDiagonal_unit]

lemma to_from :
    (toDiagonal D X Y ρ τ hρ hτ hY).comp (fromDiagonal D X Y ρ τ hρ hτ hP L hL) =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearMap.comp_apply,fromDiagonal_mk,map_smul,toDiagonal_unit D X Y ρ τ hρ hτ hY L hL,
    Algebra.smul_def,mul_one]
  rfl

def diagonalEquiv :
    invariantH D X Y ρ τ hρ hτ ≃ₗ[D] D ⧸ relationIdeal D X Y :=
  LinearEquiv.ofLinearMap (toDiagonal D X Y ρ τ hρ hτ hY) (fromDiagonal D X Y ρ τ hρ hτ hP L hL)
    (to_from D X Y ρ τ hρ hτ hY hP L hL) (from_to D X Y ρ τ hρ hτ hY hP L hL)

lemma diagonalEquiv_pure (l : Module.Dual D P) (p : MvPolynomial ι k) :
    diagonalEquiv D X Y ρ τ hρ hτ hY hP L hL (ofPure D X Y ρ τ hρ hτ l (Y p)) =
      Ideal.Quotient.mk (relationIdeal D X Y) (l (X p)) :=
  toDiagonal_pure D X Y ρ τ hρ hτ hY l p

end IsoComm.V23.Koszul
