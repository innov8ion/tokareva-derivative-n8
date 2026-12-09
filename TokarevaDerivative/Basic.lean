module

public import TokarevaDerivative.Lemmas.Reduction
public import TokarevaDerivative.Lemmas.Cert.All

@[expose] public section

/-!
# The certificates for `repTables` and the conditional theorem

`certificates_aux` reads the three properties of each listed function off the certificate
checks. `derivative_of_classification` combines the reduction, the affine transport and the
certificates. `hypotheses_satisfiable` shows that the conclusion of the conditional theorem is
not vacuous: there is a balanced function of degree at most `3` on `𝔽₂⁸` with a nonzero period.
The classification hypothesis itself is not shown to be satisfiable here. It is the published
result of Gillot and Langevin.
-/

namespace TokarevaDerivative

open Finset MvPolynomial

theorem certificates_aux : ∀ t ∈ repTables,
    IsBalanced (ofTable t : BoolFun 7) ∧ HasDegreeLE (ofTable t : BoolFun 7) 3 ∧
      IsBentDerivative (lift (ofTable t : BoolFun 7)) := by
  intro t ht
  rw [Cert.repTables_eq, List.mem_map] at ht
  obtain ⟨p, hp, rfl⟩ := ht
  exact of_checkCert p (List.all_eq_true.1 Cert.allCerts_ok p hp)

theorem derivative_of_classification (R : List ℕ)
    (hcert : ∀ t ∈ R, IsBentDerivative (lift (ofTable t : BoolFun 7)))
    (hclass : ∀ h : BoolFun 7, IsBalanced h → HasDegreeLE h 3 →
      ∃ t ∈ R, ∃ (L : (Fin 7 → ZMod 2) ≃ₗ[ZMod 2] (Fin 7 → ZMod 2)) (b : Fin 7 → ZMod 2),
        ∀ x, h x = ofTable t (L x + b))
    (f : BoolFun 8) (hb : IsBalanced f) (hd : HasDegreeLE f 3)
    (hp : ∃ a, a ≠ 0 ∧ IsPeriod f a) : IsBentDerivative f := by
  obtain ⟨a, ha, hpa⟩ := hp
  obtain ⟨h, L, hfL, hbal, hdeg⟩ := exists_lift_of_period_aux f a ha hpa
  obtain ⟨t, ht, L7, b, hA⟩ := hclass h (hbal hb) (hdeg 3 hd)
  have h1 : IsBentDerivative (lift (ofTable t : BoolFun 7)) := hcert t ht
  have h2 : IsBentDerivative (lift h) := by
    have : h = fun y => (ofTable t : BoolFun 7) (L7 y + b) := funext hA
    rw [this, lift_comp_affine]
    exact h1.comp_affine _ _
  have h3 : IsBentDerivative (fun x => f (L x + 0)) := by
    have : (fun x => f (L x + 0)) = lift h := by funext x; rw [add_zero, hfL]
    rwa [this]
  exact (comp_affine_iff f L 0).1 h3

/-! ### non-vacuity -/

theorem isBalanced_lift {n : ℕ} {h : BoolFun n} (hb : IsBalanced h) : IsBalanced (lift h) := by
  unfold IsBalanced at *
  rw [card_filter_eq_one] at *
  have hsum : ∑ x, (lift h x).val = ∑ y, (h y).val + ∑ y, (h y).val := by
    rw [sum_cons]
    simp [lift]
  rw [hsum, pow_succ]
  omega

theorem hasDegreeLE_lift {n d : ℕ} {h : BoolFun n} (hd : HasDegreeLE h d) :
    HasDegreeLE (lift h) d := by
  obtain ⟨p, hp, hpe⟩ := hd
  refine ⟨rename Fin.succ p, (totalDegree_rename_le _ _).trans hp, fun x => ?_⟩
  rw [eval_rename, hpe]
  rfl

theorem isPeriod_lift {n : ℕ} (h : BoolFun n) : IsPeriod (lift h) (Pi.single 0 1) := by
  intro x
  have : Fin.tail (x + Pi.single 0 1) = Fin.tail x := by
    funext j
    simp [Fin.tail]
  simp [lift, this]

/-- Non-vacuity: a balanced function of algebraic degree at most `3` on `𝔽₂⁸` with a nonzero
period exists, so the conclusion of `derivative_of_classification` is not about an empty
class. -/
theorem hypotheses_satisfiable :
    ∃ f : BoolFun 8, IsBalanced f ∧ HasDegreeLE f 3 ∧ ∃ a, a ≠ 0 ∧ IsPeriod f a := by
  have h := certificates_aux 0x8e7235fa5350e8d89f9cdb14e814ac9c (by
    rw [Cert.repTables_eq]; decide +kernel)
  refine ⟨lift (ofTable 0x8e7235fa5350e8d89f9cdb14e814ac9c), isBalanced_lift h.1,
    hasDegreeLE_lift h.2.1, Pi.single 0 1, fun h0 => ?_, isPeriod_lift _⟩
  have := congrFun h0 0
  simp at this

end TokarevaDerivative

end
