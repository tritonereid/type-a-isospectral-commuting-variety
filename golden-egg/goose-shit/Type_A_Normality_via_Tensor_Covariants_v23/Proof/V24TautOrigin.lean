import Proof.V24TautApply
import Proof.V23Zero

/-!
# Agreement of the two augmentations in degree zero

The isomorphism in the support-and-depth argument is normalized on the
ideal of the union of mixed diagonals. At every Čech vertex both maps
carry such a polynomial to its literal image in the chart ring.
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

open CategoryTheory V19.Cech.Direct V19.Hyper IsoComm.V23.Symmetric
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

lemma match_at_origin {A B : Type} [CommRing A] [CommRing B] {t q : ℕ}
    {X : Square A q t} {Y : Cube B t} {Z : Cube A q} {e : A ≃+* B}
    (r : Rows X Y e) (c : Columns X Z) (y : (Rows.src Y e).X 0) (x : Z.Term 0)
    (h : c.lift 0 x = r.lift 0 y) : c.inclusion.f 0 x = r.inclusion.f 0 y := by
  let u : X.grid.slice 0 := c.inclusion.f 0 x
  let v : X.grid.slice 0 := r.inclusion.f 0 y
  change u = v
  apply Subtype.ext
  funext i j
  by_cases hij : i+j = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hij
    change X.grid.atom 0 0 (c.lift 0 x) 0 0 = X.grid.flip.atom 0 0 (r.lift 0 y) 0 0
    rw [Bicomplex.Table.atom_self,Bicomplex.Table.atom_self,h]
  · rw [u.property i j hij,v.property i j hij]

lemma lift_origin (p : unionIdeal n m) :
    (columns n m).lift 0 (polyH0 n m p).val =
      (rows n m).lift 0 (kernelIso n m (polyH0 n m p)).val := by
  funext S D
  let x : (global n m).part S.val := (kernelIso n m (polyH0 n m p)).val S
  change mk D.val (inc S.val (exchange n m p.val)) = mk D.val (secVal (forgetPart x))
  exact congrArg (mk D.val) (Subtype.ext (comparison36H0_apply p S).symm)

theorem match_kernel (x : Ker (P n m)) :
    (fromGraphs n m).f 0 x.val = (fromProduct n m).f 0 (kernelIso n m x).val := by
  obtain ⟨p,rfl⟩ := (polyH0 n m).surjective x
  exact match_at_origin (rows n m) (columns n m) _ _ (lift_origin p)

theorem match_zero (n m : ℕ) :
    Hmap (fromGraphs n m) 0 = (degreeZero n m).hom ≫ Hmap (fromProduct n m) 0 := by
  apply ModuleCat.hom_ext
  ext x : 1
  apply (zeroIso (total n m)).toLinearEquiv.injective
  apply Subtype.ext
  change ((zeroIso _).hom (Hmap (fromGraphs n m) 0 x)).val =
    ((zeroIso _).hom (Hmap (fromProduct n m) 0 ((degreeZero n m).hom x))).val
  rw [zeroIso_apply,zeroIso_apply,degreeZero,atZero_apply]
  exact match_kernel _

end IsoComm.V23.Taut
