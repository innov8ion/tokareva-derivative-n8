module

public import TokarevaDerivative

@[expose] public section

/-!
# Solution

The five theorems of `Challenge.lean`, proved from `TokarevaDerivative.Basic` and
`TokarevaDerivative.Lemmas`, over the definitions of `TokarevaDerivative.Defs`, which
`Challenge.lean` restates verbatim.
-/

namespace TokarevaDerivative

/-- `repTables` has 768 entries. -/
theorem repTables_length : repTables.length = 768 := by
  decide +kernel

/-- **The certificates.** Each of the 768 functions `h` listed in `repTables` is balanced and has
algebraic degree at most `3`, and `h`, as a function of the last seven coordinates of `𝔽₂⁸`, is a
derivative of a bent function. -/
theorem certificates : ∀ t ∈ repTables,
    IsBalanced (ofTable t : BoolFun 7) ∧ HasDegreeLE (ofTable t : BoolFun 7) 3 ∧
      IsBentDerivative (lift (ofTable t : BoolFun 7)) :=
  certificates_aux

/-- **Affine changes of variables.** For an invertible linear map `L` of `𝔽₂ⁿ` and a vector `b`,
the function `x ↦ f(L x + b)` is a derivative of a bent function exactly when `f` is. -/
theorem isBentDerivative_comp_affine {n : ℕ} (f : BoolFun n)
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2) :
    IsBentDerivative (fun x => f (L x + b)) ↔ IsBentDerivative f :=
  comp_affine_iff f L b

/-- **Reduction.** A function `f` on `𝔽₂ⁿ⁺¹` with a nonzero period is, after an invertible linear
change of variables, a function `h` of the last `n` coordinates. If `f` is balanced then so is
`h`, and every bound on the algebraic degree of `f` holds for `h`. -/
theorem exists_lift_of_period {n : ℕ} (f : BoolFun (n + 1)) (a : Fin (n + 1) → ZMod 2)
    (ha : a ≠ 0) (hp : IsPeriod f a) :
    ∃ (h : BoolFun n) (L : (Fin (n + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 1) → ZMod 2)),
      (∀ x, f (L x) = lift h x) ∧ (IsBalanced f → IsBalanced h) ∧
        ∀ d, HasDegreeLE f d → HasDegreeLE h d :=
  exists_lift_of_period_aux f a ha hp

/-- **Tokareva's derivative conjecture in dimension 8, given the classification.** Suppose that
every balanced Boolean function of algebraic degree at most `3` on `𝔽₂⁷` is affinely equivalent
to one of the 768 functions listed in `repTables`, which is what the classification of Gillot and
Langevin asserts. Then every balanced Boolean function on `𝔽₂⁸` of algebraic degree at most
`3 = 8/2 - 1` with a nonzero period is a derivative of a bent function. The hypothesis is not
proved here. -/
theorem tokarevaDerivative_eight_of_classification
    (hclass : ∀ h : BoolFun 7, IsBalanced h → HasDegreeLE h 3 →
      ∃ t ∈ repTables, ∃ (L : (Fin 7 → ZMod 2) ≃ₗ[ZMod 2] (Fin 7 → ZMod 2))
        (b : Fin 7 → ZMod 2), ∀ x, h x = ofTable t (L x + b)) :
    ∀ f : BoolFun 8, IsBalanced f → HasDegreeLE f 3 → (∃ a, a ≠ 0 ∧ IsPeriod f a) →
      IsBentDerivative f :=
  derivative_of_classification repTables (fun t ht => (certificates_aux t ht).2.2) hclass

end TokarevaDerivative

end
