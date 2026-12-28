import Proof.V23KoszulPairing

/-!
# Cyclicity and the annihilator of the invariant cokernel

Averaging on the first algebra and polynomial generation of the second
reduce any compatible pairing to its value on one distinguished tensor.
-/

noncomputable section
namespace IsoComm.V23.Koszul
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 560000

@[instance_reducible] def cardInvertible (k D G : Type) [Field k] [CharZero k] [CommRing D] [Algebra k D]
    [Group G] [Fintype G] : Invertible (Fintype.card G : D) :=
  IsUnit.invertible (by
    have h : IsUnit (Fintype.card G : k) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    simpa only [map_natCast] using h.map (algebraMap k D))

variable (D : Type) [CommRing D] {P Q k G ι : Type}
  [CommRing P] [Algebra D P] [CommRing Q] [Algebra D Q]
  [CommRing k] [Algebra k P] [Algebra k Q] [Group G]
  (X : MvPolynomial ι k →ₐ[k] P) (Y : MvPolynomial ι k →ₐ[k] Q)
  (ρ : G →* (P ≃ₐ[D] P)) (τ : G →* (Q ≃ₐ[D] Q)) [Fintype G]
  (hP : ∀ p : P, ∃ a : D, ∑ g : G, ρ g p = algebraMap D P a)
  (L : Module.Dual D P) (hL : L 1 = 1)

include hP hL in
lemma dual_average (l : Module.Dual D P) :
    (∑ g : G, l.comp (ρ g).toLinearMap) =
      l 1 • ∑ g : G, L.comp (ρ g).toLinearMap := by
  ext p
  obtain ⟨a,ha⟩ := hP p
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply,← map_sum,ha]
  rw [show algebraMap D P a = a • (1 : P) by rw [Algebra.smul_def,mul_one],map_smul,map_smul,
    hL,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]

variable [Invertible (Fintype.card G : D)]
  {N : Type} [AddCommGroup N] [Module D N] (F : Compatible D X Y ρ τ N)

include hP hL in
lemma compatible_one (l : Module.Dual D P) :
    F.val 1 l = l 1 • F.val 1 L := by
  have h (u : Module.Dual D P) (g : G) : F.val 1 (u.comp (ρ g).toLinearMap) = F.val 1 u := by
    rw [← ((mem_compatible D X Y ρ τ F.val).mp F.property).2 g, map_one]
  have e := congrArg (F.val 1) (dual_average D ρ hP L hL l)
  simp only [map_sum,map_smul,h,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul D] at e
  rw [smul_comm (l 1)] at e
  exact (invOf_smul_smul (Fintype.card G : D) _).symm.trans
    ((congrArg (fun z : N => ⅟(Fintype.card G : D) • z) e).trans (invOf_smul_smul _ _))

variable [Algebra k D] [IsScalarTower k D P] [IsScalarTower k D Q]

include hP hL in
lemma compatible_polynomial (p : MvPolynomial ι k) (l : Module.Dual D P) :
    F.val (Y p) l = l (X p) • F.val 1 L := by
  induction p using MvPolynomial.induction_on generalizing l with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq,AlgHom.commutes,AlgHom.commutes,
      IsScalarTower.algebraMap_apply k D P, IsScalarTower.algebraMap_apply k D Q]
    let b := algebraMap k D a
    rw [show algebraMap D P b = b • (1 : P) by rw [Algebra.smul_def,mul_one],
      show algebraMap D Q b = b • (1 : Q) by rw [Algebra.smul_def,mul_one],
      map_smul,LinearMap.smul_apply,map_smul,compatible_one D X Y ρ τ hP L hL F,
      smul_assoc]
  | add p q hp hq =>
    rw [map_add,map_add X,map_add,LinearMap.add_apply,hp,hq,map_add,add_smul]
  | mul_X p i hp =>
    rw [map_mul Y,map_mul X,mul_comm (Y p),mul_comm (X p),
      ((mem_compatible D X Y ρ τ F.val).mp F.property).1,hp]
    rfl

include hP hL in
lemma compatible_combination (s : MvPolynomial ι k →₀ D) (l : Module.Dual D P) :
    F.val (Finsupp.linearCombination D Y s) l =
      l (Finsupp.linearCombination D X s) • F.val 1 L := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply,compatible_polynomial D X Y ρ τ hP L hL F,
    Finset.sum_smul,smul_assoc]

include hP hL in
lemma compatible_relations :
    relationIdeal D X Y ≤ LinearMap.ker (LinearMap.toSpanSingleton D N (F.val 1 L)) := by
  apply relation_le
  intro s hs l
  change l (Finsupp.linearCombination D X s) • F.val 1 L = 0
  rw [← compatible_combination D X Y ρ τ hP L hL F,hs,map_zero,LinearMap.zero_apply]

include hP hL in
lemma compatible_ext (hY : Submodule.span D (Set.range Y) = ⊤)
    (F' : Compatible D X Y ρ τ N) (h : F.val 1 L = F'.val 1 L) : F = F' := by
  apply Subtype.ext
  apply on_generators D Y hY
  intro p
  apply LinearMap.ext
  intro l
  rw [compatible_polynomial D X Y ρ τ hP L hL F,compatible_polynomial D X Y ρ τ hP L hL F',h]

end IsoComm.V23.Koszul
