import Proof.V24TautShift

/-!
# Translation on Čech cochains of the marked family

A translation acts semilinearly, respects the differential and carries
polynomial pullbacks to polynomial pullbacks.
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

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def reseat {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (I : Ideal B)
    (u : B →+* B) (v : A →+* A) (hu : I ≤ I.comap u) (hv : ∀ r, u (f r) = f (v r)) :
    Quotients.M f I →ₛₗ[v] Quotients.M f I where
  toFun := Ideal.quotientMap I u hu
  map_add' x y := map_add (Ideal.quotientMap I u hu) x y
  map_smul' p x := by
    obtain ⟨x,rfl⟩ := Quotients.surj f I x
    change Quotients.pack f I (u (f p * x)) = Quotients.pack f I (f (v p) * u x)
    rw [map_mul,hv]

def moveMark (S : Finset (Fin (count m n))) (D : Finset (Fin m)) (a : ℂ) :
    Mark S D →ₛₗ[(shift n D a).toRingHom] Mark S D :=
  reseat (chartHom S) (incidence S D) ((translate n D a).act S) (shift n D a).toRingHom
    (translate_preserves D a) (fun p => by
      change (translate n D a).act S (onChart S (exchange n m p)) =
        onChart S (exchange n m (shift n D a p))
      rw [ZEndo.act_onChart,translate_exchange])

lemma move_mk (D : Finset (Fin m)) (a : ℂ) (x : U S) :
    moveMark S D a (mk D x) = mk D ((translate n D a).act S x) := rfl

lemma move_res (h : S ⊆ T) (a : ℂ) (x : Mark S D) :
    moveMark T D a (restrictS h D x) = restrictS h D (moveMark S D a x) := by
  obtain ⟨x,rfl⟩ := mk_surj S D x
  rw [restrictS_mk,move_mk,move_mk,restrictS_mk,act_res]

lemma move_cancel (a : ℂ) (x : Mark S D) : moveMark S D a (moveMark S D (-a) x) = x := by
  obtain ⟨x,rfl⟩ := mk_surj S D x
  rw [move_mk,move_mk,translate_cancel]

lemma move_pull (S : Finset (Fin (count m n))) (D : Finset (Fin m)) (a : ℂ) (p : R n m) :
    moveMark S D a (graphPull S D (polyPack n D p)) =
      graphPull S D (polyPack n D (shift n D a p)) := by
  rw [graphPull_mk,graphPull_mk,move_mk,inc_eq,inc_eq,ZEndo.act_onChart,translate_exchange]

def motion (n : ℕ) (D : Finset (Fin m)) (j : ℕ) (a : ℂ) :
    (column n D).Term j →ₛₗ[(shift n D a).toRingHom] (column n D).Term j where
  toFun x S := moveMark S.val D a (x S)
  map_add' x y := funext fun S => map_add (moveMark S.val D a) (x S) (y S)
  map_smul' p x := funext fun S => map_smulₛₗ (moveMark S.val D a) p (x S)

lemma motion_cancel {j : ℕ} (a : ℂ) (x : (column n D).Term j) :
    motion n D j a (motion n D j (-a) x) = x := funext fun _ => move_cancel a _

lemma motion_d {j : ℕ} (a : ℂ) (x : (column n D).Term j) :
    motion n D (j+1) a ((column n D).d j x) =
      (column n D).d j (motion n D j a x) := by
  funext S
  change moveMark S.val D a ((column n D).d j x S) = _
  rw [Cube.d_apply,Cube.d_apply,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smulₛₗ,sign,map_pow,map_neg,map_one]
  exact congrArg (sign (R n m) S.val k.val • ·)
    (move_res (without_subset S k) a (x (without S k)))

end IsoComm.V23.Taut
