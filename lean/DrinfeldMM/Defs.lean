-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.ComputeDegree

/-!
# Definitions

`AddPolyModule p Ω` is an `𝔽_p[t]`-module structure on a field `Ω` in which `t` acts by an additive
polynomial of degree at least two. A Drinfeld module, with its scalars restricted to
`A₀ = 𝔽_p[t]` as in §1.2, is such a structure: its `φ_t` is additive of degree `p^d ≥ 2`.

`denisP` and `denisR` are the two additive polynomials of §1.1, written as functions:
`P = t + τ` and `R = t + (s + t)τ + τ²`, where `τ` is squaring and `s = √t`.
-/

@[expose] public section

open Polynomial

namespace DrinfeldMM

section General

/-- An `𝔽_p[t]`-module structure on `Ω` whose action of `t` is the additive polynomial `poly`,
of degree at least two. -/
structure AddPolyModule (p : ℕ) (Ω : Type*) [Field Ω] [Algebra (ZMod p) Ω] where
  /-- The action of `t`, as an `𝔽_p`-linear map. -/
  T : Ω →ₗ[ZMod p] Ω
  /-- The polynomial `φ_t`. -/
  poly : Ω[X]
  T_eq_eval : ∀ x, T x = poly.eval x
  two_le_natDegree : 2 ≤ poly.natDegree

variable {p : ℕ} {Ω : Type*} [Field Ω] [Algebra (ZMod p) Ω]

/-- The action `φ_a` of `a ∈ 𝔽_p[t]`. -/
noncomputable def AddPolyModule.act (φ : AddPolyModule p Ω) (a : (ZMod p)[X]) :
    Module.End (ZMod p) Ω :=
  aeval φ.T a

/-- A point of `Ω^g` is torsion for `Φ = (φ_i)_i` if one nonzero `a ∈ 𝔽_p[t]` annihilates
every coordinate. -/
def IsTorsion {g : ℕ} (φ : Fin g → AddPolyModule p Ω) (x : Fin g → Ω) : Prop :=
  ∃ a : (ZMod p)[X], a ≠ 0 ∧ ∀ i, (φ i).act a (x i) = 0

/-- The operator `(φ_{i, t^{c_i}})_i` on `Ω^g`. Equation (1) takes `c_i = D / d_i`. -/
noncomputable def syncOp {g : ℕ} (φ : Fin g → AddPolyModule p Ω) (c : Fin g → ℕ) :
    (Fin g → Ω) → Fin g → Ω :=
  fun x i => (φ i).act (X ^ c i) (x i)

end General

section Denis

variable {k : Type*} [CommRing k]

/-- `P = t + τ`, the Carlitz polynomial of §1.1, as a function. -/
def denisP (t x : k) : k := t * x + x ^ 2

/-- `R = t + (s + t)τ + τ²` of §1.1, as a function, where `s = √t`. -/
def denisR (s t y : k) : k := t * y + (s + t) * y ^ 2 + y ^ 4

end Denis

/-- The curve `x = y²` in `Ω²`. -/
def denisCurve (Ω : Type*) [Field Ω] : Set (Fin 2 → Ω) :=
  Set.range fun y : Ω => ![y ^ 2, y]

section DenisModules

variable {Ω : Type*} [Field Ω] [Algebra (ZMod 2) Ω]

theorem charP_two_of_algebra : CharP Ω 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact charP_of_injective_algebraMap (algebraMap (ZMod 2) Ω).injective 2

theorem sq_add_of_algebra (x y : Ω) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have := charP_two_of_algebra (Ω := Ω)
  exact CharTwo.add_sq x y

theorem pow_four_add_of_algebra (x y : Ω) : (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  have h : ∀ z : Ω, z ^ 4 = (z ^ 2) ^ 2 := fun z => by ring
  rw [h, h x, h y, sq_add_of_algebra, sq_add_of_algebra]

theorem algebraMap_zmod_two_sq (c : ZMod 2) :
    (algebraMap (ZMod 2) Ω c) ^ 2 = algebraMap (ZMod 2) Ω c := by
  have h : ∀ d : ZMod 2, d ^ 2 = d := by decide
  rw [← map_pow, h]

theorem algebraMap_zmod_two_pow_four (c : ZMod 2) :
    (algebraMap (ZMod 2) Ω c) ^ 4 = algebraMap (ZMod 2) Ω c := by
  have h : (algebraMap (ZMod 2) Ω c) ^ 4 = ((algebraMap (ZMod 2) Ω c) ^ 2) ^ 2 := by ring
  rw [h, algebraMap_zmod_two_sq, algebraMap_zmod_two_sq]

/-- `P = t + τ` as an `𝔽₂[t]`-module structure on `Ω` (§1.1). -/
noncomputable def denisPModule (t : Ω) : AddPolyModule 2 Ω where
  T :=
    { toFun := denisP t
      map_add' := fun x y => by
        simp only [denisP]
        rw [sq_add_of_algebra]
        ring
      map_smul' := fun c x => by
        simp only [denisP, Algebra.smul_def, RingHom.id_apply]
        rw [mul_pow, algebraMap_zmod_two_sq]
        ring }
  poly := C t * X + X ^ 2
  T_eq_eval := fun x => by simp [denisP]
  two_le_natDegree := by
    have h : (C t * X + X ^ 2 : Ω[X]).natDegree = 2 := by compute_degree!
    rw [h]

/-- `R = t + (s + t)τ + τ²` as an `𝔽₂[t]`-module structure on `Ω` (§1.1). -/
noncomputable def denisRModule (s t : Ω) : AddPolyModule 2 Ω where
  T :=
    { toFun := denisR s t
      map_add' := fun x y => by
        simp only [denisR]
        rw [sq_add_of_algebra, pow_four_add_of_algebra]
        ring
      map_smul' := fun c x => by
        simp only [denisR, Algebra.smul_def, RingHom.id_apply]
        rw [mul_pow, mul_pow, algebraMap_zmod_two_sq, algebraMap_zmod_two_pow_four]
        ring }
  poly := C t * X + C (s + t) * X ^ 2 + X ^ 4
  T_eq_eval := fun x => by simp [denisR]
  two_le_natDegree := by
    have h : (C t * X + C (s + t) * X ^ 2 + X ^ 4 : Ω[X]).natDegree = 4 := by compute_degree!
    rw [h]
    norm_num

end DenisModules

end DrinfeldMM
