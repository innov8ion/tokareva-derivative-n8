module

public import TokarevaDerivative.Lemmas.Checker

@[expose] public section

/-!
# What the checkers compute

`getT_cnt`: the leaf of `cnt n t` at the path `ω` is the number of `x` with
`f(x) + ⟨x, ω⟩ = 1`, where `f = ofTable t`. Since `W_f(ω) = 2ⁿ - 2 · #{x | f(x) + ⟨x, ω⟩ = 1}`,
a table that passes `check` is the table of a bent function, and `of_checkCert` turns the three
checks on a pair `(h, g)` into the statement about `ofTable h`.
-/

namespace TokarevaDerivative

open Finset MvPolynomial

/-- The leaf of a tree at the path `ω`: left where `ω₀ = 0`, right otherwise. -/
def getT : (n : ℕ) → Tr n → (Fin n → ZMod 2) → ℕ
  | 0 => fun a _ => a
  | n + 1 => fun q ω => if ω 0 = 0 then getT n q.1 (Fin.tail ω) else getT n q.2 (Fin.tail ω)

theorem getT_zipT (f : ℕ → ℕ → ℕ) : ∀ (n : ℕ) (a b : Tr n) (ω : Fin n → ZMod 2),
    getT n (zipT f n a b) ω = f (getT n a ω) (getT n b ω)
  | 0, _, _, _ => rfl
  | n + 1, a, b, ω => by
    simp only [getT, zipT]
    split_ifs <;> exact getT_zipT f n _ _ _

theorem allT_getT (p : ℕ → Bool) : ∀ (n : ℕ) (a : Tr n) (ω : Fin n → ZMod 2),
    allT p n a = true → p (getT n a ω) = true
  | 0, _, _, h => h
  | n + 1, a, ω, h => by
    simp only [allT, Bool.and_eq_true] at h
    simp only [getT]
    split_ifs
    · exact allT_getT p n _ _ h.1
    · exact allT_getT p n _ _ h.2

theorem sum_cons {M : Type*} [AddCommMonoid M] {m : ℕ} (F : (Fin (m + 1) → ZMod 2) → M) :
    ∑ x, F x = ∑ x : Fin m → ZMod 2, F (Fin.cons 0 x) + ∑ x : Fin m → ZMod 2, F (Fin.cons 1 x) := by
  rw [← (Fin.consEquiv fun _ => ZMod 2).sum_comp, Fintype.sum_prod_type]
  exact Fin.sum_univ_two _

theorem dot_cons {m : ℕ} (a c : ZMod 2) (x ω : Fin m → ZMod 2) :
    dot (Fin.cons a x : Fin (m + 1) → ZMod 2) (Fin.cons c ω) = a * c + dot x ω := by
  simp [dot, Fin.sum_univ_succ]

theorem index_cons {m : ℕ} (a : ZMod 2) (x : Fin m → ZMod 2) :
    index (Fin.cons a x : Fin (m + 1) → ZMod 2) = a.val * 2 ^ m + index x := by
  simp [index, Fin.sum_univ_succ]

theorem index_lt : ∀ {m : ℕ} (x : Fin m → ZMod 2), index x < 2 ^ m
  | 0, x => by simp [index]
  | m + 1, x => by
    rw [← Fin.cons_self_tail x, index_cons]
    have h1 := index_lt (Fin.tail x)
    have h2 : (x 0).val ≤ 1 := Nat.le_of_lt_succ (ZMod.val_lt (x 0))
    calc (x 0).val * 2 ^ m + index (Fin.tail x) < 1 * 2 ^ m + 2 ^ m := by
          have := Nat.mul_le_mul_right (2 ^ m) h2; omega
      _ = 2 ^ (m + 1) := by ring

theorem ofTable_cons_zero {m : ℕ} (t : ℕ) (x : Fin m → ZMod 2) :
    ofTable t (Fin.cons 0 x : Fin (m + 1) → ZMod 2) = ofTable (t % 2 ^ 2 ^ m) x := by
  simp [ofTable, index_cons, Nat.testBit_mod_two_pow, index_lt]

theorem ofTable_cons_one {m : ℕ} (t : ℕ) (x : Fin m → ZMod 2) :
    ofTable t (Fin.cons 1 x : Fin (m + 1) → ZMod 2) = ofTable (t / 2 ^ 2 ^ m) x := by
  simp [ofTable, index_cons, Nat.testBit_div_two_pow, ZMod.val_one, Nat.add_comm]

/-- Number of `x` with `f x + ⟨x, ω⟩ = 1`. -/
def ones {n : ℕ} (f : BoolFun n) (ω : Fin n → ZMod 2) : ℕ := ∑ x, (f x + dot x ω).val

theorem val_add_one (u : ZMod 2) : (u + 1).val + u.val = 1 := by revert u; decide

theorem ones_le {n : ℕ} (f : BoolFun n) (ω : Fin n → ZMod 2) : ones f ω ≤ 2 ^ n := by
  calc ones f ω ≤ ∑ _x : Fin n → ZMod 2, 1 :=
        Finset.sum_le_sum fun x _ => Nat.le_of_lt_succ (ZMod.val_lt _)
    _ = 2 ^ n := by simp

theorem ones_cons {m : ℕ} (t : ℕ) (c : ZMod 2) (ω : Fin m → ZMod 2) :
    ones (ofTable t : BoolFun (m + 1)) (Fin.cons c ω) =
      ones (ofTable (t % 2 ^ 2 ^ m) : BoolFun m) ω +
        (if c = 0 then ones (ofTable (t / 2 ^ 2 ^ m) : BoolFun m) ω
          else 2 ^ m - ones (ofTable (t / 2 ^ 2 ^ m) : BoolFun m) ω) := by
  unfold ones
  rw [sum_cons]
  simp only [dot_cons, ofTable_cons_zero, ofTable_cons_one, zero_mul, zero_add, one_mul]
  congr 1
  split_ifs with hc
  · simp [hc]
  · have hc1 : c = 1 := by revert c; decide
    subst hc1
    have key : ∑ x : Fin m → ZMod 2, (ofTable (t / 2 ^ 2 ^ m) x + (1 + dot x ω)).val +
        ∑ x : Fin m → ZMod 2, (ofTable (t / 2 ^ 2 ^ m) x + dot x ω).val = 2 ^ m := by
      rw [← Finset.sum_add_distrib]
      have : ∀ x : Fin m → ZMod 2, (ofTable (t / 2 ^ 2 ^ m) x + (1 + dot x ω)).val +
          (ofTable (t / 2 ^ 2 ^ m) x + dot x ω).val = 1 := by
        intro x
        rw [show ofTable (t / 2 ^ 2 ^ m) x + (1 + dot x ω) = ofTable (t / 2 ^ 2 ^ m) x + dot x ω + 1
          by ring]
        exact val_add_one _
      simp [this]
    omega

theorem getT_cnt : ∀ (n t : ℕ), t < 2 ^ 2 ^ n → ∀ ω : Fin n → ZMod 2,
    getT n (cnt n t) ω = ones (ofTable t : BoolFun n) ω
  | 0, t, ht, ω => by
    have ht' : t < 2 := by simpa using ht
    simp only [getT, cnt, ones, univ_unique, sum_singleton]
    interval_cases t
    · simp [ofTable, index, dot]
    · simp [ofTable, index, dot]
      rfl
  | n + 1, t, ht, ω => by
    have hlo : t % 2 ^ 2 ^ n < 2 ^ 2 ^ n := Nat.mod_lt _ (by positivity)
    have hhi : t / 2 ^ 2 ^ n < 2 ^ 2 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      convert ht using 2; ring
    conv_rhs => rw [← Fin.cons_self_tail ω, ones_cons]
    simp only [getT, cnt]
    split_ifs with h0
    · rw [getT_zipT, getT_cnt n _ hlo, getT_cnt n _ hhi]; rfl
    · rw [getT_zipT, getT_cnt n _ hlo, getT_cnt n _ hhi]

theorem sgn_eq (u : ZMod 2) : sgn u = 1 - 2 * (u.val : ℤ) := by revert u; decide

theorem walsh_eq {n : ℕ} (f : BoolFun n) (ω : Fin n → ZMod 2) :
    walsh f ω = 2 ^ n - 2 * (ones f ω : ℤ) := by
  simp [walsh, ones, sgn_eq, Finset.sum_sub_distrib, Finset.mul_sum]

theorem isBent_of_allT (g : ℕ) (hg : g < 2 ^ 256) (h : allT okB 8 (cnt 8 g) = true) :
    IsBent (ofTable g : BoolFun 8) := by
  intro ω
  have h1 := allT_getT okB 8 _ ω h
  rw [getT_cnt 8 g (by simpa using hg)] at h1
  rw [walsh_eq]
  simp only [okB, Bool.or_eq_true] at h1
  rcases h1 with h1 | h1 <;> rw [Nat.eq_of_beq_eq_true h1] <;> norm_num

theorem ofTable_xor {n : ℕ} (u v : ℕ) (x : Fin n → ZMod 2) :
    ofTable (Nat.xor u v) x = ofTable u x + ofTable v x := by
  have : (Nat.xor u v).testBit (index x) = (u.testBit (index x) ^^ v.testBit (index x)) :=
    Nat.testBit_xor u v (index x)
  simp only [ofTable, this]
  cases u.testBit (index x) <;> cases v.testBit (index x) <;> decide

theorem cons_add_single {m : ℕ} (a : ZMod 2) (y : Fin m → ZMod 2) :
    (Fin.cons a y : Fin (m + 1) → ZMod 2) + Pi.single 0 1 = Fin.cons (a + 1) y := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Fin.succ_ne_zero]

theorem isBentDerivative_of_check (h g : ℕ) (hc : check h g = true) :
    IsBentDerivative (lift (ofTable h : BoolFun 7)) := by
  simp only [check, Bool.and_eq_true, Nat.blt_eq] at hc
  obtain ⟨hg, hx, hall⟩ := hc
  replace hx := Nat.eq_of_beq_eq_true hx
  refine ⟨ofTable g, isBent_of_allT g hg hall, Pi.single 0 1, fun x => ?_⟩
  rw [← Fin.cons_self_tail x, cons_add_single]
  have hx0 : x 0 = 0 ∨ x 0 = 1 := by generalize x 0 = a; revert a; decide
  simp only [lift, Fin.tail_cons, ← hx, ofTable_xor]
  rcases hx0 with h0 | h0 <;> rw [h0]
  · rw [show (0 : ZMod 2) + 1 = 1 by decide, ofTable_cons_zero, ofTable_cons_one]
    exact add_comm _ _
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, ofTable_cons_zero, ofTable_cons_one]
    rfl

/-! ### balanced -/

theorem getT_zero : ∀ (n : ℕ) (a : Tr n), getT n a 0 = firstT n a
  | 0, _ => rfl
  | n + 1, a => by
    have h : Fin.tail (0 : Fin (n + 1) → ZMod 2) = 0 := rfl
    simp only [getT, firstT, Pi.zero_apply, ite_true, h]
    exact getT_zero n a.1

theorem card_filter_eq_one {n : ℕ} (f : BoolFun n) :
    (univ.filter fun x => f x = 1).card = ∑ x, (f x).val := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  generalize f x = u
  revert u
  decide

theorem ones_zero {n : ℕ} (f : BoolFun n) : ones f 0 = ∑ x, (f x).val := by simp [ones, dot]

theorem isBalanced_of_checkBal (h : ℕ) (hc : checkBal h = true) :
    IsBalanced (ofTable h : BoolFun 7) := by
  simp only [checkBal, Bool.and_eq_true, Nat.blt_eq] at hc
  obtain ⟨hh, hb⟩ := hc
  have h64 := Nat.eq_of_beq_eq_true hb
  rw [← getT_zero, getT_cnt 7 h (by simpa using hh), ones_zero] at h64
  unfold IsBalanced
  rw [card_filter_eq_one, h64]
  norm_num

/-! ### degree -/

noncomputable def polyT : (n : ℕ) → ℕ → MvPolynomial (Fin n) (ZMod 2)
  | 0 => fun t => C (if t.testBit 0 then 1 else 0)
  | n + 1 => fun t =>
    rename Fin.succ (polyT n (t % 2 ^ 2 ^ n)) +
      X 0 * rename Fin.succ (polyT n (Nat.xor (t % 2 ^ 2 ^ n) (t / 2 ^ 2 ^ n)))

theorem polyT_zero : ∀ n : ℕ, polyT n 0 = 0
  | 0 => by simp [polyT]
  | n + 1 => by
    simp [polyT, polyT_zero n]

theorem eval_polyT : ∀ (n t : ℕ) (x : Fin n → ZMod 2), eval x (polyT n t) = ofTable t x
  | 0, t, x => by simp [polyT, ofTable, index]
  | n + 1, t, x => by
    rw [← Fin.cons_self_tail x]
    generalize x 0 = a
    generalize Fin.tail x = y
    have ha : a = 0 ∨ a = 1 := by revert a; decide
    have hcomp : (Fin.cons a y : Fin (n + 1) → ZMod 2) ∘ Fin.succ = y := by funext i; simp
    simp only [polyT, map_add, map_mul, eval_X, eval_rename, Fin.cons_zero, hcomp]
    rw [eval_polyT n, eval_polyT n, ofTable_xor]
    have e0 : ∀ u v : ZMod 2, u + 0 * (u + v) = u := by decide
    have e1 : ∀ u v : ZMod 2, u + 1 * (u + v) = v := by decide
    rcases ha with rfl | rfl
    · rw [ofTable_cons_zero, e0]
    · rw [ofTable_cons_one, e1]

theorem totalDegree_polyT_le : ∀ n t : ℕ, (polyT n t).totalDegree ≤ degT n t
  | 0, t => by
    simp only [polyT, degT]
    exact (totalDegree_C _).le
  | n + 1, t => by
    simp only [polyT, degT]
    refine (totalDegree_add _ _).trans (max_le_max ?_ ?_)
    · exact (totalDegree_rename_le _ _).trans (totalDegree_polyT_le n _)
    · cases hd : Nat.beq (Nat.xor (t % 2 ^ 2 ^ n) (t / 2 ^ 2 ^ n)) 0
      · simp only [Bool.cond_false]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, add_comm]
        exact Nat.succ_le_succ ((totalDegree_rename_le _ _).trans (totalDegree_polyT_le n _))
      · rw [Nat.eq_of_beq_eq_true hd, polyT_zero]
        simp

theorem hasDegreeLE_of_checkDeg (h : ℕ) (hc : checkDeg h = true) :
    HasDegreeLE (ofTable h : BoolFun 7) 3 :=
  ⟨polyT 7 h, (totalDegree_polyT_le 7 h).trans (Nat.le_of_ble_eq_true hc), eval_polyT 7 h⟩

/-! ### a certificate that passes all three checks -/

theorem of_checkCert (p : ℕ × ℕ) (hp : checkCert p = true) :
    IsBalanced (ofTable p.1 : BoolFun 7) ∧ HasDegreeLE (ofTable p.1 : BoolFun 7) 3 ∧
      IsBentDerivative (lift (ofTable p.1 : BoolFun 7)) := by
  simp only [checkCert, Bool.and_eq_true] at hp
  exact ⟨isBalanced_of_checkBal _ hp.2.1, hasDegreeLE_of_checkDeg _ hp.2.2,
    isBentDerivative_of_check _ _ hp.1⟩

/-- Tamper test: changing one binary digit of `g`, or of `h`, makes `check` fail. -/
theorem check_tamper :
    check 0x8e7235fa5350e8d89f9cdb14e814ac9c
      0xdbb6e5e2f43c8e4a401eca545907686f55c4d018a76c6692df821140b113c4f3 = true ∧
    check 0x8e7235fa5350e8d89f9cdb14e814ac9c
      0xdbb6e5e2f43c8e4a401eca545907686f55c4d018a76c6692df821140b113c4f2 = false ∧
    check 0x8e7235fa5350e8d89f9cdb14e814ac9d
      0xdbb6e5e2f43c8e4a401eca545907686f55c4d018a76c6692df821140b113c4f3 = false := by
  decide +kernel

/-- Tamper test: an unbalanced table, the table of a function of degree `7`, and a table that
is too long are rejected. -/
theorem checkBal_checkDeg_tamper :
    checkBal 0x8e7235fa5350e8d89f9cdb14e814ac9d = false ∧
    checkDeg 0x8000 = false ∧ checkBal (2 ^ 128 + 0x8e7235fa5350e8d89f9cdb14e814ac9c) = false := by
  decide +kernel

end TokarevaDerivative

end
