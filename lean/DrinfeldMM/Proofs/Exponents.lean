-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldMM.Defs
public import Mathlib.Data.Nat.ModEq

/-! # Exponents for the finite-field characters and the local uniformizer -/

namespace DrinfeldMM

private theorem small_power {p h : ℕ} (hp : 2 ≤ p) (i : Fin h) :
    2 * p ^ (i : ℕ) ≤ p ^ h := by
  calc
    _ ≤ p * p ^ (i : ℕ) := Nat.mul_le_mul_right _ hp
    _ = p ^ (i.val + 1) := (pow_succ' p i.val).symm
    _ ≤ p ^ h := Nat.pow_le_pow_right (by omega) i.isLt

/-- Opposite signs cannot coincide. Equality would make the sum exactly
p^h - 1. Neither exponent could then be zero, so p would divide this sum. -/
private theorem power_sum_ne_zero {p h : ℕ} (hp : 2 ≤ p) (hk : 5 < p ^ h)
    (i j : Fin h) :
    (↑(p ^ i.val) + ↑(p ^ j.val) : ZMod (p ^ h - 1)) ≠ 0 := by
  intro he
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at he
  have hi := small_power hp i
  have hj := small_power hp j
  have hpos := Nat.pow_pos (n := i.val) (show 0 < p by omega)
  have hsum := Nat.eq_of_dvd_of_lt_two_mul (by omega) he (by omega)
  have hi' : i.val ≠ 0 := by
    intro e
    rw [e, pow_zero] at hsum
    omega
  have hj' : j.val ≠ 0 := by
    intro e
    rw [e, pow_zero] at hsum
    omega
  have hd : p ∣ p ^ h - (p ^ i.val + p ^ j.val) :=
    Nat.dvd_sub (dvd_pow_self p (show h ≠ 0 by have := i.isLt; omega))
      (dvd_add (dvd_pow_self p hi') (dvd_pow_self p hj'))
  rw [show p ^ h - (p ^ i.val + p ^ j.val) = 1 by omega] at hd
  have := Nat.le_of_dvd (by decide : 0 < 1) hd
  omega

/-- The signed Frobenius exponents are pairwise distinct on the unit group. -/
public theorem lemma_4_1_exponents_distinct_proved (p h : ℕ) [Fact p.Prime] (hk : 5 < p ^ h) :
    Function.Injective fun js : Fin h × Bool =>
      (((if js.2 then 1 else -1 : ℤ) * (p : ℤ) ^ (js.1 : ℕ) : ℤ) : ZMod (p ^ h - 1)) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have same (i j : Fin h)
      (he : (↑(p ^ i.val) : ZMod (p ^ h - 1)) = ↑(p ^ j.val)) : i = j := by
    have hi := small_power hp i
    have hj := small_power hp j
    rw [ZMod.natCast_eq_natCast_iff] at he
    exact Fin.ext (Nat.pow_right_injective hp (he.eq_of_lt_of_lt (by omega) (by omega)))
  rintro ⟨i, si⟩ ⟨j, sj⟩ he
  have hne := power_sum_ne_zero hp hk i j
  simp only [Nat.cast_pow] at same hne
  cases si <;> cases sj <;>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, Int.cast_neg,
      Int.cast_pow, Int.cast_natCast] at he
  · exact Prod.ext (same i j (neg_inj.mp he)) rfl
  · exact (hne (neg_eq_iff_add_eq_zero.mp he)).elim
  · exact (hne (eq_neg_iff_add_eq_zero.mp he)).elim
  · exact Prod.ext (same i j he) rfl

/-- Lift the nonzero residue -1/m to its least positive representative. -/
public theorem sec9_1_uniformizer_exponents_proved (p m : ℕ) [Fact p.Prime] (hm : ¬ p ∣ m) :
    ∃ a : ℤ, ∃ b : ℕ, 1 ≤ b ∧ b < p ∧ (p : ℤ) * a - (m : ℤ) * b = 1 := by
  have hn : (m : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff m p).mp hm
  let z := -(m : ZMod p)⁻¹
  have hz : z.val ≠ 0 := mt (ZMod.val_eq_zero z).mp (neg_ne_zero.mpr (inv_ne_zero hn))
  have hd : p ∣ m * z.val + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_zmod_val, Nat.cast_one]
    unfold z
    rw [mul_neg, mul_inv_cancel₀ hn, neg_add_cancel]
  obtain ⟨a, ha⟩ := hd
  refine ⟨a, z.val, Nat.pos_of_ne_zero hz, z.val_lt, ?_⟩
  have he : (m : ℤ) * z.val + 1 = (p : ℤ) * a := by exact_mod_cast ha
  omega

end DrinfeldMM
