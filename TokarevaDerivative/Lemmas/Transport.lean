module

public import TokarevaDerivative.Lemmas.Soundness

@[expose] public section

/-!
# Affine changes of variables

`IsBent` and `IsBentDerivative` are preserved by `x ↦ L x + b`, for `L` an invertible linear map
of `𝔽₂ⁿ` and `b` a vector.
-/

namespace TokarevaDerivative

open Finset MvPolynomial

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by revert a b; decide
theorem abs_sgn (a : ZMod 2) : |sgn a| = 1 := by revert a; decide

theorem dot_add_left {n : ℕ} (u v ω : Fin n → ZMod 2) : dot (u + v) ω = dot u ω + dot v ω := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem exists_dot_linear {n : ℕ} (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (ω : Fin n → ZMod 2) : ∃ ω' : Fin n → ZMod 2, ∀ y, dot (L y) ω = dot y ω' := by
  refine ⟨Matrix.vecMul ω (LinearMap.toMatrix' L), fun y => ?_⟩
  change dotProduct (L y) ω = dotProduct y _
  rw [← LinearMap.toMatrix'_mulVec L y, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]

theorem sgn_shift (G D c : ZMod 2) : sgn (G + (D - c)) = sgn c * sgn (G + D) := by
  revert G D c; decide

theorem IsBent.comp_affine {n : ℕ} {g : BoolFun n} (hg : IsBent g)
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2) :
    IsBent (fun x => g (L x + b)) := by
  intro ω
  obtain ⟨ω', hω'⟩ := exists_dot_linear (L.symm : (Fin n → ZMod 2) →ₗ[ZMod 2] _) ω
  have key : walsh (fun x => g (L x + b)) ω = sgn (dot b ω') * walsh g ω' := by
    unfold walsh
    calc ∑ x, sgn (g (L x + b) + dot x ω)
        = ∑ x, sgn (dot b ω') * sgn (g (L x + b) + dot (L x + b) ω') := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hx : dot x ω = dot (L x + b) ω' - dot b ω' := by
            have h1 := hω' (L x)
            simp only [LinearEquiv.coe_coe, L.symm_apply_apply] at h1
            rw [dot_add_left, h1]
            ring
          rw [hx, sgn_shift]
      _ = ∑ y, sgn (dot b ω') * sgn (g y + dot y ω') :=
          (L.toEquiv.trans (Equiv.addRight b)).sum_comp
            fun y => sgn (dot b ω') * sgn (g y + dot y ω')
      _ = sgn (dot b ω') * ∑ y, sgn (g y + dot y ω') := (Finset.mul_sum _ _ _).symm
  rw [key, abs_mul, abs_sgn, one_mul]
  exact hg ω'

theorem IsBentDerivative.comp_affine {n : ℕ} {f : BoolFun n} (h : IsBentDerivative f)
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2) :
    IsBentDerivative (fun x => f (L x + b)) := by
  obtain ⟨g, hg, a, ha⟩ := h
  refine ⟨fun x => g (L x + b), hg.comp_affine L b, L.symm a, fun x => ?_⟩
  simp only [map_add, L.apply_symm_apply]
  rw [add_right_comm]
  exact ha (L x + b)

theorem comp_affine_iff {n : ℕ} (f : BoolFun n)
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2) :
    IsBentDerivative (fun x => f (L x + b)) ↔ IsBentDerivative f := by
  refine ⟨fun h => ?_, fun h => h.comp_affine L b⟩
  have h1 := h.comp_affine L.symm (L.symm b)
  have h2 : (fun x => f (L (L.symm x + L.symm b) + b)) = f := by
    funext x
    simp only [map_add, L.apply_symm_apply]
    congr 1
    funext i
    have e : ∀ u v : ZMod 2, u + v + v = u := by decide
    exact e _ _
  rwa [h2] at h1

end TokarevaDerivative

end
