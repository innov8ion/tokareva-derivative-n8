# Bent-function certificates for Tokareva's derivative conjecture in dimension 8, in Lean 4

A Boolean function f on 𝔽₂ⁿ (n even) is *bent* when every Walsh coefficient W_f(ω) = ∑ₓ (−1)^(f(x) + ⟨x, ω⟩) has absolute value 2^(n/2).

> **Derivative conjecture** (Tokareva 2016). For even n, every balanced Boolean function on 𝔽₂ⁿ of algebraic degree at most n/2 − 1 with a nonzero period is a derivative g(x) + g(x + a) of a bent function g.

The conjecture holds for n ≤ 6 and is false for every even n ≥ 10 ([arXiv:2610.32239](https://arxiv.org/abs/2610.32239)). This repository is about the remaining case, n = 8.

- Palomar Registry: [PALOMAR-2026-12-10-000046](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-10-000046)
- Zenodo archive: [10.5281/zenodo.25062387](https://doi.org/10.5281/zenodo.25062387) (all versions)

**What is proved here, and what is not.**

- **Proved, with no hypotheses.** Each of 768 listed functions on 𝔽₂⁷ is balanced, has degree at most 3 and is a derivative of a bent function on 𝔽₂⁸. They are the balanced functions among the 3,486 class representatives in Gillot and Langevin's classification of the functions of degree at most 3 on 𝔽₂⁷ under affine equivalence. Lean's kernel checks an explicit bent function for each. Being a derivative of a bent function is preserved by affine changes of variables, and a function on 𝔽₂⁸ with a nonzero period reduces to a function of seven coordinates.
- **Proved under one hypothesis.** The n = 8 case of the conjecture, assuming that the 768 listed functions represent *every* balanced function of degree at most 3 on 𝔽₂⁷.
- **Not proved here.** That hypothesis. It is the computer classification of V. Gillot and P. Langevin, [*Classification of some cosets of the Reed–Muller code*](https://doi.org/10.1007/s12095-023-00652-4) (Cryptogr. Commun. 2023, [arXiv:2208.02469](https://arxiv.org/abs/2208.02469)). So this is not a complete formal proof of the n = 8 case. Lean also does not check that the 768 tables are the ones in their published file; `tools/check_tables.py` checks that outside Lean.

```lean
theorem TokarevaDerivative.certificates : ∀ t ∈ repTables,
    IsBalanced (ofTable t : BoolFun 7) ∧ HasDegreeLE (ofTable t : BoolFun 7) 3 ∧
      IsBentDerivative (lift (ofTable t : BoolFun 7))

theorem TokarevaDerivative.isBentDerivative_comp_affine {n : ℕ} (f : BoolFun n)
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2) :
    IsBentDerivative (fun x => f (L x + b)) ↔ IsBentDerivative f

theorem TokarevaDerivative.exists_lift_of_period {n : ℕ} (f : BoolFun (n + 1))
    (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0) (hp : IsPeriod f a) :
    ∃ (h : BoolFun n) (L : (Fin (n + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 1) → ZMod 2)),
      (∀ x, f (L x) = lift h x) ∧ (IsBalanced f → IsBalanced h) ∧
        ∀ d, HasDegreeLE f d → HasDegreeLE h d

theorem TokarevaDerivative.tokarevaDerivative_eight_of_classification
    (hclass : ∀ h : BoolFun 7, IsBalanced h → HasDegreeLE h 3 →
      ∃ t ∈ repTables, ∃ (L : (Fin 7 → ZMod 2) ≃ₗ[ZMod 2] (Fin 7 → ZMod 2))
        (b : Fin 7 → ZMod 2), ∀ x, h x = ofTable t (L x + b)) :
    ∀ f : BoolFun 8, IsBalanced f → HasDegreeLE f 3 → (∃ a, a ≠ 0 ∧ IsPeriod f a) →
      IsBentDerivative f
```

`repTables` is a list of 768 truth tables (`repTables_length`), `ofTable t` is the function with truth table `t`, and `lift h` is `h` as a function of the last seven coordinates of 𝔽₂⁸.

## Status of the result

The certificates were found by computer search on 9 December 2026. A literature search on the same day found the conjecture stated as verified for n ≤ 6 only (Shaporenko's 2024 thesis, whose third chapter presents results published in his 2023 article; Potapov, arXiv:2303.16547v3). The result has had one independent AI review of the computation and no peer review. The Lean statements and the metadata had one statement audit on Claude Opus 5.5, a different model of the same family, in a fresh read-only context, which returned PASS. The search itself is not part of the proof and is not in this repository.

## How the proof works

1. **Reduction.** If f on 𝔽₂⁸ has a nonzero period a, an invertible linear map sending the first basis vector to a turns f into a function h of the last seven coordinates. h is balanced of degree at most 3 when f is.
2. **Classification (assumed).** h is affinely equivalent to one of the 768 listed functions.
3. **Certificates.** For each listed function r there is a bent g on 𝔽₂⁸ with g(0, y) + g(1, y) = r(y). The kernel computes, for each g, the 256 counts #{x : g(x) + ⟨x, ω⟩ = 1} by a recursive halving of the truth table, and checks that each is 120 or 136, which is |W_g(ω)| = 16.
4. **Transport.** An affine change of the seven variables extends to 𝔽₂⁸, and bent derivatives are preserved by affine changes of variables, so f is a derivative of a bent function.

`TokarevaDerivative/Lemmas/Soundness.lean` proves that the functions the kernel runs compute what they are meant to, and includes tamper tests: a certificate with one changed digit is rejected.

## Files

| Path | Contents |
| --- | --- |
| `Challenge.lean` | The statements to audit: the definitions, the 768 tables and the five theorems, Mathlib imports only |
| `Solution.lean` | The proved theorems; `comparator.json` checks them against `Challenge.lean` |
| `TokarevaDerivative/Defs.lean` | The definitions and `repTables`, as in `Challenge.lean` |
| `TokarevaDerivative/Basic.lean` | The certificates for `repTables`, the conditional theorem, and a non-vacuity check |
| `TokarevaDerivative/Lemmas/Checker.lean` | The functions the kernel runs |
| `TokarevaDerivative/Lemmas/Soundness.lean` | What those functions compute |
| `TokarevaDerivative/Lemmas/Transport.lean` | Affine changes of variables |
| `TokarevaDerivative/Lemmas/Reduction.lean` | The reduction from a period |
| `TokarevaDerivative/Lemmas/Cert/` | Generated: the 768 certificates, 16 per kernel check |
| `tools/certificates.json` | The certificates: for each function, its algebraic normal form, truth table, and a bent function |
| `tools/gen_certs.py` | Writes `Lemmas/Cert/` from the certificates; `--check` compares |
| `tools/check_tables.py` | Checks the 768 tables against Gillot and Langevin's file `B-0-3-7.dat` |
| `tools/verify_certificates.py` | Checks the certificates without Lean: each function is balanced of degree at most 3, each bent function is bent, and the derivative condition holds |
| `formalization.yaml` | Sources, scope and AI use, in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) format |
| `scripts/`, `.github/` | The [Palomar](https://palomar-registry.org/) template's checks, run in CI |

## Building

Pinned to Lean v4.35.0-rc2 and the matching Mathlib. Every Lean file is a module, as the Palomar registry requires.

```sh
lake exe cache get               # fetch prebuilt Mathlib
lake build                       # about a minute once Mathlib is cached; about 3 GB of memory
python3 tools/gen_certs.py --check
./scripts/kernels-local.sh       # replay in the NanoDa and con-ron kernels
```

The sources contain no `sorry` outside `Challenge.lean`, no `native_decide`, and use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

To check the tables against the published classification, download `B-0-3-7.dat` from <https://langevin.univ-tln.fr/project/agl7/aglclass.html> and run `python3 tools/check_tables.py B-0-3-7.dat`.

To check the certificates themselves without Lean, run `python3 tools/verify_certificates.py`, or `python3 tools/verify_certificates.py B-0-3-7.dat` to compare them with the published file as well. It needs only Python 3 and shares no code with the Lean proof or with the search that found the certificates; it reads algebraic normal forms the same way `tools/check_tables.py` does.

## Credits and AI use

- **Classification:** Valérie Gillot and Philippe Langevin. **Conjecture:** Natalia Tokareva.
- **Certificates and formalization:** David I. Goldstick ([ORCID 0009-0000-3722-2887](https://orcid.org/0009-0000-3722-2887)), 2026.

The search and the formalization were produced with Claude (Anthropic) in Claude Code, using the model Claude Fable 5.2, under the direction of David I. Goldstick, who is responsible for this work. The Lean kernel checks the proofs; whether the Lean statements say what is intended can be reviewed in `Challenge.lean`.

## References

- N. N. Tokareva, *On the set of derivatives of a Boolean bent function*, Prikl. Diskr. Mat. Prilozh. 9 (2016), 35 (in Russian). doi:10.17223/2226308X/9/14
- V. Gillot, P. Langevin, *Classification of some cosets of the Reed–Muller code*, Cryptogr. Commun. 15 (2023), 1129–1137. doi:10.1007/s12095-023-00652-4
- A. Shaporenko, *Derivatives of bent functions in connection with the bent sum decomposition problem*, Des. Codes Cryptogr. 91 (2023), 1607–1625. doi:10.1007/s10623-022-01167-4
- A. S. Shaporenko, *Construction of bent functions based on their derivatives and related open questions*, Candidate of Sciences dissertation, Novosibirsk State University, 2024 (in Russian).
- Y. Feng, H. Jiang, G. Li, T. Li, L. Tang, *A counterexample to Tokareva's conjecture on sums of two bent functions*, arXiv:2610.32239 (2026).
- V. N. Potapov, *Existence of balanced functions that are not derivative of bent functions*, REDUNDANCY 2023, IEEE, 51–53. doi:10.1109/Redundancy59964.2023.10330175
- V. N. Potapov, *Upper bounds on the numbers of binary plateaued and bent functions*, Cryptogr. Commun. 16 (2024), 1347–1356. doi:10.1007/s12095-024-00766-3; arXiv:2303.16547v3
