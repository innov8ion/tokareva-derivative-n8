module

public import TokarevaDerivative.Defs

@[expose] public section

/-!
# The functions the kernel runs

A Boolean function on `𝔽₂ⁿ` is given by its truth table, a natural number below `2^(2^n)`.
`cnt n t` computes, for all `ω` at once, the number of `x` with `f(x) + ⟨x, ω⟩ = 1`, by splitting
the table in two halves `n` times. The result is a complete binary tree of depth `n`, encoded as
nested pairs, whose leaf at the path `ω` is the count for `ω`. A function on `𝔽₂⁸` is bent
exactly when all 256 counts are `120` or `136`.

What these functions compute is proved in `TokarevaDerivative.Lemmas.Soundness`.
-/

namespace TokarevaDerivative

/-- Complete binary trees of depth `n` with natural numbers at the leaves. -/
def Tr : ℕ → Type
  | 0 => ℕ
  | n + 1 => Tr n × Tr n

/-- Combine two trees leaf by leaf. -/
def zipT (f : ℕ → ℕ → ℕ) : (n : ℕ) → Tr n → Tr n → Tr n
  | 0 => fun a b => f a b
  | n + 1 => fun p q => (zipT f n p.1 q.1, zipT f n p.2 q.2)

/-- Every leaf satisfies `p`. -/
def allT (p : ℕ → Bool) : (n : ℕ) → Tr n → Bool
  | 0 => fun a => p a
  | n + 1 => fun q => allT p n q.1 && allT p n q.2

/-- The leftmost leaf. -/
def firstT : (n : ℕ) → Tr n → ℕ
  | 0 => fun a => a
  | n + 1 => fun q => firstT n q.1

/-- The tree of counts `#{x | f(x) + ⟨x, ω⟩ = 1}` over all `ω`, for the function on `𝔽₂ⁿ` with
truth table `t < 2^(2^n)`. -/
def cnt : (n : ℕ) → ℕ → Tr n
  | 0 => fun t => t
  | n + 1 => fun t =>
    let lo := cnt n (t % 2 ^ 2 ^ n)
    let hi := cnt n (t / 2 ^ 2 ^ n)
    (zipT Nat.add n lo hi, zipT (fun l h => l + (2 ^ n - h)) n lo hi)

/-- The two counts a bent function on `𝔽₂⁸` may have. -/
def okB (c : ℕ) : Bool := Nat.beq c 120 || Nat.beq c 136

/-- `g < 2^256` is the truth table of a bent function on `𝔽₂⁸` whose two halves differ by the
truth table `h`. -/
def check (h g : ℕ) : Bool :=
  Nat.blt g (2 ^ 256) && (Nat.beq (Nat.xor (g / 2 ^ 128) (g % 2 ^ 128)) h && allT okB 8 (cnt 8 g))

/-- `h < 2^128` is the truth table of a balanced function on `𝔽₂⁷`. -/
def checkBal (h : ℕ) : Bool := Nat.blt h (2 ^ 128) && Nat.beq (firstT 7 (cnt 7 h)) 64

/-- An upper bound for the algebraic degree of the function on `𝔽₂ⁿ` with truth table `t`, from
`f(x₀, y) = f(0, y) + x₀ (f(0, y) + f(1, y))`. -/
def degT : (n : ℕ) → ℕ → ℕ
  | 0 => fun _ => 0
  | n + 1 => fun t =>
    max (degT n (t % 2 ^ 2 ^ n))
      (bif Nat.beq (Nat.xor (t % 2 ^ 2 ^ n) (t / 2 ^ 2 ^ n)) 0 then 0
        else degT n (Nat.xor (t % 2 ^ 2 ^ n) (t / 2 ^ 2 ^ n)) + 1)

/-- The function on `𝔽₂⁷` with truth table `h` has algebraic degree at most `3`. -/
def checkDeg (h : ℕ) : Bool := Nat.ble (degT 7 h) 3

/-- All three checks on a pair `(h, g)`. -/
def checkCert (p : ℕ × ℕ) : Bool := check p.1 p.2 && (checkBal p.1 && checkDeg p.1)

end TokarevaDerivative

end
