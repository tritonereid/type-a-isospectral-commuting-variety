import Proof.V19CxFrameOverlap

/-!
# Families and marked coordinates obtained from chart homomorphisms
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


lemma Data.col_eq_iff (D E : Data m T) {b : Box m} (hD : D.Normalized b)
    (hE : E.Normalized b) : D.ideal = E.ideal ↔ ∀ p q, D.c p q = E.c p q := by
  refine ⟨fun h p q => ?_,D.ideal_eq_of_col E⟩
  have he := D.rel_mem hD p q
  rw [h,E.mem_ideal,Data.rel,map_sub,E.normal_mon,E.normalized_combine hE,sub_eq_zero] at he
  exact he.symm

abbrev Marked (S : Finset (Fin (count n m))) (T : Type*) [CommRing T] :=
  Chart S T × (Fin n → T) × (Fin n → T)

variable [Algebra ℂ T]

def point (a : ↥S) (f : A S →ₐ[ℂ] T) : Marked S T :=
  ((fromHom a f).chart a (fromHom_plus a f), f ∘ sx S, f ∘ sy S)

theorem point_ideal (a : ↥S) (f : A S →ₐ[ℂ] T) :
    (point a f).1.val = (family a).map (MvPolynomial.map f.toRingHom) :=
  ((canonical a).map_ideal f.toRingHom (canonical_normalized a)).symm

theorem point_eq (a b : ↥S) (f : A S →ₐ[ℂ] T) : point a f = point b f := by
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [point_ideal,point_ideal,family_eq a b]

def pointBasis (a : ↥S) (f : A S →ₐ[ℂ] T) :
    (Fin m → T) ≃ₗ[T] Plane T ⧸ (point a f).1.val :=
  ((point a f).1.property a).basisEquiv

lemma pointBasis_single (a : ↥S) (f : A S →ₐ[ℂ] T) (j : Fin m) :
    pointBasis a f (Pi.single j 1) =
      Ideal.Quotient.mk _ (mon (box a j).1.val (box a j).2.val) := by
  rw [pointBasis,BasisAt.basisEquiv_apply,combine_single]

lemma pointBasis_mon (a : ↥S) (f : A S →ₐ[ℂ] T) (p q : ℕ) :
    (pointBasis a f).symm (Ideal.Quotient.mk _ (mon p q)) = fun i => f (Smooth.col a p q i) := by
  have h : BasisAt (fromHom a f).ideal (box a) := (point a f).1.property a
  change h.coordinates (mon p q) = (fromHom a f).c p q
  rw [← Data.normal_unique _ (fromHom_plus a f).1 h,Data.normal_mon]

lemma point_iff (a : ↥S) (f : A S →ₐ[ℂ] T) (I : Chart S T) (x y : Fin n → T) :
    point a f = (I,x,y) ↔
      (∀ p q i, f (Smooth.col a p q i) = (I.table a).c p q i) ∧
      (∀ i, f (sx S i) = x i) ∧ ∀ i, f (sy S i) = y i := by
  have he := (fromHom a f).col_eq_iff (I.table a) (fromHom_plus a f).1 (I.table_plus a).1
  rw [I.table_ideal] at he
  constructor
  · intro hp
    have hi : (fromHom a f).ideal = I.val := congrArg (fun u => u.1.val) hp
    exact ⟨fun p q i => congrFun (he.mp hi p q) i,
      fun i => congrArg (fun u => u.2.1 i) hp, fun i => congrArg (fun u => u.2.2 i) hp⟩
  · rintro ⟨h,hx,hy⟩
    exact Prod.ext (Subtype.ext (he.mpr (fun p q => funext (h p q))))
      (Prod.ext (funext hx) (funext hy))

end IsoComm.V19.Hilb.Frame

