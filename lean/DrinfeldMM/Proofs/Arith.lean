-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring

/-!
# Arithmetic steps: Lemma 2.1 and equation (3)
-/

open Polynomial

namespace DrinfeldMM

public theorem lemma_2_1_exponent_criterion_proved {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X])
    (hf : 0 < f.natDegree) (n : ℕ) (hn : 0 < n) (ci cj a : ℕ) :
    f ^ (n * ci) = f ^ (n * (cj * p ^ a)) ↔ ci = cj * p ^ a := by
  constructor
  · intro h
    have hdeg := congrArg natDegree h
    rw [natDegree_pow, natDegree_pow] at hdeg
    exact Nat.eq_of_mul_eq_mul_left hn (Nat.eq_of_mul_eq_mul_right hf hdeg)
  · intro h
    rw [h]

public theorem eq3_exponent_identity_proved (b e D eEi ei di mi ci : ℕ) (hE : e = eEi * ei)
    (hd : di = ei * mi) (hc : D = di * ci) (hD : D ∣ b * e) (hDpos : 0 < D) :
    b * eEi = b * e / D * ci * mi := by
  obtain ⟨q, hq⟩ := hD
  have hdiv : b * e / D = q := by rw [hq, Nat.mul_div_cancel_left q hDpos]
  rw [hdiv]
  have hei : 0 < ei := by
    rcases Nat.eq_zero_or_pos ei with h | h
    · subst h
      simp [hc, hd] at hDpos
    · exact h
  apply Nat.eq_of_mul_eq_mul_right hei
  calc b * eEi * ei = b * e := by rw [hE]; ring
    _ = D * q := hq
    _ = q * ci * mi * ei := by rw [hc, hd]; ring

end DrinfeldMM
