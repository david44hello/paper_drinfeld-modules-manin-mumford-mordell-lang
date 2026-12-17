-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldMM.Defs
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.LinearCombination

/-!
# The unequal-rank example of §1.1

`P = t + τ` and `R = t + (s + t)τ + τ²` in characteristic two with `s² = t`. The identity
`τR = P²τ` is checked coefficient by coefficient (`denis_identity`). Applied along the powers of `R`
it gives `(R_a y)² = P_{a(t²)}(y²)` for every `a ∈ 𝔽₂[t]` (`sq_actR`), from which the torsion,
stability and non-stability statements follow.
-/

open Polynomial

namespace DrinfeldMM

section Identity

variable {k : Type*} [CommRing k] [CharP k 2]

theorem two_eq_zero_of_charP_two : (2 : k) = 0 := by
  exact_mod_cast CharP.cast_eq_zero k 2

public theorem sec1_1_denis_identity_proved (s t : k) (hst : s ^ 2 = t) (y : k) :
    (denisR s t y) ^ 2 = t ^ 2 * y ^ 2 + (t + t ^ 2) * y ^ 4 + y ^ 8 ∧
      t ^ 2 * y ^ 2 + (t + t ^ 2) * y ^ 4 + y ^ 8 = denisP t (denisP t (y ^ 2)) := by
  have h2 := two_eq_zero_of_charP_two (k := k)
  constructor
  · simp only [denisR]
    linear_combination
      (t * y * ((s + t) * y ^ 2) + t * y * y ^ 4 + (s + t) * y ^ 2 * y ^ 4 + s * t * y ^ 4) * h2 +
        y ^ 4 * hst
  · simp only [denisP]
    linear_combination (-(t * y ^ 6)) * h2

end Identity

variable {Ω : Type*} [Field Ω] [Algebra (ZMod 2) Ω]

theorem denisPModule_T_apply (t v : Ω) : (denisPModule t).T v = denisP t v := rfl

theorem denisRModule_T_apply (s t v : Ω) : (denisRModule s t).T v = denisR s t v := rfl

theorem charP_two_inst : CharP Ω 2 := charP_two_of_algebra

/-- `(R(z))² = P(P(z²))`. -/
theorem sq_denisR (s t : Ω) (hst : s ^ 2 = t) (z : Ω) :
    (denisR s t z) ^ 2 = denisP t (denisP t (z ^ 2)) := by
  have := charP_two_inst (Ω := Ω)
  obtain ⟨h1, h2⟩ := sec1_1_denis_identity_proved s t hst z
  rw [h1, h2]

/-- `(Rⁿ(y))² = P²ⁿ(y²)`. -/
theorem sq_denisR_iter (s t : Ω) (hst : s ^ 2 = t) (n : ℕ) (y : Ω) :
    (((denisRModule s t).T ^ n) y) ^ 2 = ((denisPModule t).T ^ (2 * n)) (y ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hR : ((denisRModule s t).T ^ (n + 1)) y =
        denisR s t (((denisRModule s t).T ^ n) y) := by
      rw [pow_succ', Module.End.mul_apply, denisRModule_T_apply]
    have hP : ∀ v, ((denisPModule t).T ^ (2 * (n + 1))) v =
        denisP t (denisP t (((denisPModule t).T ^ (2 * n)) v)) := by
      intro v
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pow_succ', pow_succ', Module.End.mul_apply,
        Module.End.mul_apply, denisPModule_T_apply, denisPModule_T_apply]
    rw [hR, sq_denisR s t hst, ih, hP]

theorem algebraMap_smul_sq (c : ZMod 2) (z : Ω) : (c • z) ^ 2 = c • z ^ 2 := by
  rw [Algebra.smul_def, Algebra.smul_def, mul_pow, algebraMap_zmod_two_sq]

/-- `(R_a(y))² = P_{a(t²)}(y²)` for every `a ∈ 𝔽₂[t]`. -/
theorem sq_actR (s t : Ω) (hst : s ^ 2 = t) (a : (ZMod 2)[X]) (y : Ω) :
    ((denisRModule s t).act a y) ^ 2 = (denisPModule t).act (expand (ZMod 2) 2 a) (y ^ 2) := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [AddPolyModule.act, map_add, LinearMap.add_apply] at hp hq ⊢
    rw [sq_add_of_algebra, hp, hq]
  | monomial n c =>
    simp only [AddPolyModule.act, aeval_monomial, expand_monomial, Module.End.mul_apply,
      Module.algebraMap_end_apply]
    rw [algebraMap_smul_sq, sq_denisR_iter s t hst, mul_comm 2 n]

public theorem sec1_1_denis_torsion_proved (s t : Ω) (hst : s ^ 2 = t) (y : Ω)
    (hy : IsTorsion ![denisRModule s t] ![y]) :
    IsTorsion ![denisPModule t, denisRModule s t] ![y ^ 2, y] := by
  obtain ⟨a, ha, hay⟩ := hy
  have hR : (denisRModule s t).act a y = 0 := by simpa using hay 0
  have he : expand (ZMod 2) 2 a ≠ 0 := by
    intro h
    exact ha ((expand_eq_zero (by norm_num)).mp h)
  refine ⟨a * expand (ZMod 2) 2 a, mul_ne_zero ha he, ?_⟩
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [AddPolyModule.act, map_mul, Module.End.mul_apply, ← AddPolyModule.act,
      ← AddPolyModule.act, ← sq_actR s t hst, hR]
    simp
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [AddPolyModule.act, mul_comm, map_mul, Module.End.mul_apply, ← AddPolyModule.act,
      ← AddPolyModule.act, hR]
    simp

theorem actP_X_sq (t v : Ω) : (denisPModule t).act (X ^ 2) v = denisP t (denisP t v) := by
  simp [AddPolyModule.act, sq, Module.End.mul_apply, denisPModule_T_apply]

theorem actP_X (t v : Ω) : (denisPModule t).act X v = denisP t v := by
  simp [AddPolyModule.act, denisPModule_T_apply]

theorem actR_X (s t v : Ω) : (denisRModule s t).act X v = denisR s t v := by
  simp [AddPolyModule.act, denisRModule_T_apply]

theorem syncOp_PR_21 (s t y : Ω) :
    syncOp ![denisPModule t, denisRModule s t] ![2, 1] ![y ^ 2, y] =
      ![denisP t (denisP t (y ^ 2)), denisR s t y] := by
  ext i
  fin_cases i
  · simp [syncOp, actP_X_sq]
  · simp [syncOp, actR_X]

theorem syncOp_PR_11 (s t y : Ω) :
    syncOp ![denisPModule t, denisRModule s t] ![1, 1] ![y ^ 2, y] =
      ![denisP t (y ^ 2), denisR s t y] := by
  ext i
  fin_cases i
  · simp [syncOp, actP_X]
  · simp [syncOp, actR_X]

omit [Field Ω] [Algebra (ZMod 2) Ω] in
theorem vec2_eq_iff (a b c d : Ω) : (![a, b] : Fin 2 → Ω) = ![c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

omit [Algebra (ZMod 2) Ω] in
/-- `R` is surjective on an algebraically closed field. -/
theorem denisR_surjective [IsAlgClosed Ω] (s t z : Ω) : ∃ y, denisR s t y = z := by
  have hdeg : (C t * X + C (s + t) * X ^ 2 + X ^ 4 - C z : Ω[X]).natDegree = 4 := by
    compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (C t * X + C (s + t) * X ^ 2 + X ^ 4 - C z)
    (by rw [degree_eq_natDegree (by intro h; rw [h] at hdeg; simp at hdeg), hdeg]; decide)
  refine ⟨y, ?_⟩
  simp only [IsRoot, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow] at hy
  simp only [denisR]
  linear_combination hy

public theorem sec1_1_denis_stable_proved [IsAlgClosed Ω] (s t : Ω) (hst : s ^ 2 = t) :
    syncOp ![denisPModule t, denisRModule s t] ![2, 1] '' denisCurve Ω = denisCurve Ω := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨denisR s t y, ?_⟩
    rw [syncOp_PR_21, ← sq_denisR s t hst]
  · rintro _ ⟨z, rfl⟩
    obtain ⟨y, hy⟩ := denisR_surjective s t z
    refine ⟨![y ^ 2, y], ⟨y, rfl⟩, ?_⟩
    rw [syncOp_PR_21, ← sq_denisR s t hst, hy]

public theorem sec1_1_denis_not_stable_proved [Infinite Ω] (s t : Ω) :
    ¬ syncOp ![denisPModule t, denisRModule s t] ![1, 1] '' denisCurve Ω ⊆ denisCurve Ω := by
  intro hsub
  have := charP_two_inst (Ω := Ω)
  have hall : ∀ y : Ω, denisP t (y ^ 2) = (denisR s t y) ^ 2 := by
    intro y
    obtain ⟨w, hw⟩ := hsub ⟨![y ^ 2, y], ⟨y, rfl⟩, rfl⟩
    rw [syncOp_PR_11, vec2_eq_iff] at hw
    rw [← hw.1, hw.2]
  set f : Ω[X] := (C t * X + C (s + t) * X ^ 2 + X ^ 4) ^ 2 - (C t * X ^ 2 + X ^ 4) with hf
  have hdeg : f.natDegree = 8 := by
    rw [hf]
    compute_degree!
  have hroots : ∀ y : Ω, f.IsRoot y := by
    intro y
    simp only [hf, IsRoot, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    have := hall y
    simp only [denisP, denisR] at this
    linear_combination -this
  have hzero : f = 0 :=
    eq_zero_of_infinite_isRoot f (Set.infinite_univ.mono fun y _ => hroots y)
  rw [hzero] at hdeg
  simp at hdeg

end DrinfeldMM
