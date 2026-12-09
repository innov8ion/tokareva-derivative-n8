module

public import TokarevaDerivative.Lemmas.Transport

@[expose] public section

/-!
# Reduction to a function of the last coordinates

A function on `𝔽₂ⁿ⁺¹` with a nonzero period `a` becomes `lift h` after an invertible linear
change of variables that sends the first basis vector to `a`. Balance and degree bounds pass
from `f` to `h`.
-/

namespace TokarevaDerivative

open Finset MvPolynomial

/-! ### lifting an affine change of the last coordinates -/

def consLin {n : ℕ} (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    (Fin (n + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 1) → ZMod 2) where
  toFun x := Fin.cons (x 0) (L (Fin.tail x))
  invFun x := Fin.cons (x 0) (L.symm (Fin.tail x))
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · have : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
      simp [this]
  map_smul' c x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · have : Fin.tail (c • x) = c • Fin.tail x := rfl
      simp [this]
  left_inv x := by simp
  right_inv x := by simp

theorem lift_comp_affine {n : ℕ} (r : BoolFun n)
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2) :
    lift (fun y => r (L y + b)) = fun x => lift r (consLin L x + Fin.cons 0 b) := by
  funext x
  have : Fin.tail (consLin L x + Fin.cons 0 b) = L (Fin.tail x) + b := by
    funext j
    simp [Fin.tail, consLin]
  simp [lift, this]

/-! ### moving a nonzero vector to the first basis vector -/

def transv {n : ℕ} (k : Fin n) (a : Fin n → ZMod 2) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  LinearMap.id + (LinearMap.proj k).smulRight (a - Pi.single k 1)

theorem transv_apply {n : ℕ} (k : Fin n) (a z : Fin n → ZMod 2) :
    transv k a z = z + z k • (a - Pi.single k 1) := rfl

theorem transv_involutive {n : ℕ} (k : Fin n) (a : Fin n → ZMod 2) (hk : a k = 1) :
    Function.Involutive (transv k a) := by
  intro z
  have h2 : ∀ u : ZMod 2, u + u = 0 := by decide
  have hzk : (z + z k • (a - Pi.single k 1) : Fin n → ZMod 2) k = z k := by simp [hk]
  rw [transv_apply, transv_apply, hzk, add_assoc, ← add_smul, h2, zero_smul, add_zero]

theorem exists_linearEquiv_single {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0) :
    ∃ L : (Fin (n + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 1) → ZMod 2), L (Pi.single 0 1) = a := by
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  have hk1 : a k = 1 := by
    generalize a k = u at hk
    revert u
    decide
  refine ⟨(LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.swap 0 k)).trans
    (LinearEquiv.ofInvolutive (transv k a) (transv_involutive k a hk1)), ?_⟩
  have hS : (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.swap 0 k))
      (Pi.single 0 1 : Fin (n + 1) → ZMod 2) = Pi.single k 1 := by
    funext i
    simp [LinearEquiv.funCongrLeft, LinearMap.funLeft, Pi.single_apply, Equiv.swap_apply_eq_iff]
  rw [LinearEquiv.trans_apply, hS]
  change transv k a (Pi.single k 1) = a
  rw [transv_apply, Pi.single_eq_same, one_smul]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-! ### degree under an affine substitution -/

theorem totalDegree_bind₁_le {m n : ℕ} (q : Fin n → MvPolynomial (Fin m) (ZMod 2))
    (hq : ∀ i, (q i).totalDegree ≤ 1) (p : MvPolynomial (Fin n) (ZMod 2)) :
    (bind₁ q p).totalDegree ≤ p.totalDegree := by
  have hp : bind₁ q p = ∑ v ∈ p.support, bind₁ q (monomial v (p.coeff v)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [hp]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v hv => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hv)
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (v i) (hq i))

theorem HasDegreeLE.comp {m n d : ℕ} {f : BoolFun n} (hf : HasDegreeLE f d)
    (q : Fin n → MvPolynomial (Fin m) (ZMod 2)) (hq : ∀ i, (q i).totalDegree ≤ 1) :
    HasDegreeLE (fun y : Fin m → ZMod 2 => f fun i => eval y (q i)) d := by
  obtain ⟨p, hp, hpe⟩ := hf
  refine ⟨bind₁ q p, (totalDegree_bind₁_le q hq p).trans hp, fun y => ?_⟩
  change eval y (bind₁ q p) = f fun i => eval y (q i)
  rw [← hpe]
  exact eval₂Hom_bind₁ (RingHom.id _) y q p

/-! ### reduction to a function of the last coordinates -/

theorem exists_lift_of_period_aux {n : ℕ} (f : BoolFun (n + 1)) (a : Fin (n + 1) → ZMod 2)
    (ha : a ≠ 0) (hp : IsPeriod f a) :
    ∃ (h : BoolFun n) (L : (Fin (n + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 1) → ZMod 2)),
      (∀ x, f (L x) = lift h x) ∧ (IsBalanced f → IsBalanced h) ∧
        ∀ d, HasDegreeLE f d → HasDegreeLE h d := by
  obtain ⟨L, hL⟩ := exists_linearEquiv_single a ha
  have hone : ∀ y : Fin n → ZMod 2, f (L (Fin.cons 1 y)) = f (L (Fin.cons 0 y)) := by
    intro y
    have : (Fin.cons 1 y : Fin (n + 1) → ZMod 2) = Fin.cons 0 y + Pi.single 0 1 := by
      rw [cons_add_single, zero_add]
    rw [this, map_add, hL, hp]
  refine ⟨fun y => f (L (Fin.cons 0 y)), L, fun x => ?_, fun hb => ?_, fun d hd => ?_⟩
  · have hx0 : x 0 = 0 ∨ x 0 = 1 := by generalize x 0 = u; revert u; decide
    simp only [lift]
    conv_lhs => rw [← Fin.cons_self_tail x]
    rcases hx0 with h0 | h0 <;> rw [h0]
    exact hone _
  · unfold IsBalanced at *
    rw [card_filter_eq_one] at *
    have hsum : ∑ x, (f x).val = 2 * ∑ y : Fin n → ZMod 2, (f (L (Fin.cons 0 y))).val := by
      calc ∑ x, (f x).val = ∑ x, (f (L x)).val := (L.toEquiv.sum_comp fun x => (f x).val).symm
        _ = ∑ y : Fin n → ZMod 2, (f (L (Fin.cons 0 y))).val +
              ∑ y : Fin n → ZMod 2, (f (L (Fin.cons 1 y))).val := sum_cons _
        _ = 2 * ∑ y : Fin n → ZMod 2, (f (L (Fin.cons 0 y))).val := by
          simp only [hone]; ring
    rw [hsum, pow_succ] at hb
    omega
  · let M := LinearMap.toMatrix' L.toLinearMap
    let q : Fin (n + 1) → MvPolynomial (Fin n) (ZMod 2) := fun i => ∑ j, C (M i j.succ) * X j
    have hq : ∀ i, (q i).totalDegree ≤ 1 := fun i =>
      (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ =>
        (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]))
    have hev : ∀ y : Fin n → ZMod 2, (fun i => eval y (q i)) = L (Fin.cons 0 y) := by
      intro y
      funext i
      have h1 : L (Fin.cons 0 y) = M.mulVec (Fin.cons 0 y) :=
        (LinearMap.toMatrix'_mulVec _ _).symm
      rw [h1]
      simp [q, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    have := hd.comp q hq
    simpa only [hev] using this

end TokarevaDerivative

end
