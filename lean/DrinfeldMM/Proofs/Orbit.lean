-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldMM.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Polynomial actions and synchronized orbits

A torsion point has a finite orbit because a common annihilator reduces every
coordinate action to a polynomial remainder over a finite field. Conversely,
one repetition yields a nonzero annihilator in each coordinate. Their product
is a common annihilator even when the synchronization weights differ.
-/

open Polynomial

namespace DrinfeldMM

variable {p : ℕ} {Ω : Type*} [Field Ω] [Algebra (ZMod p) Ω] {g : ℕ}

/-- The action of a power of the parameter is represented by an iterated
composition, whose ordinary degree is the corresponding power. -/
public theorem act_X_pow_polynomial (φ : AddPolyModule p Ω) (n : ℕ) :
    ∃ Q : Ω[X], Q.natDegree = φ.poly.natDegree ^ n ∧
      ∀ x, φ.act (X ^ n) x = Q.eval x := by
  induction n with
  | zero =>
    refine ⟨X, by simp, fun x => ?_⟩
    rw [eval_X, pow_zero, AddPolyModule.act, map_one]
    rfl
  | succ n ih =>
    obtain ⟨Q, hQ, heval⟩ := ih
    refine ⟨φ.poly.comp Q, ?_, fun x => ?_⟩
    · rw [natDegree_comp, hQ, pow_succ']
    · rw [eval_comp, ← heval, pow_succ', AddPolyModule.act, map_mul, aeval_X]
      exact φ.T_eq_eval _

/-- The least common multiple equalizes the degrees of the coordinate maps. -/
public theorem eq1_degree_sync_proved {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω]
    [Algebra (ZMod p) Ω] {g : ℕ} (φ : Fin g → AddPolyModule p Ω) (d : Fin g → ℕ)
    (_hd : ∀ i, 0 < d i) (hdeg : ∀ i, (φ i).poly.natDegree = p ^ d i) (i : Fin g) :
    ∃ Q : Ω[X], Q.natDegree = p ^ (Finset.univ.lcm d) ∧
      ∀ x, (φ i).act (X ^ (Finset.univ.lcm d / d i)) x = Q.eval x := by
  obtain ⟨Q, hQ, heval⟩ := act_X_pow_polynomial (φ i) (Finset.univ.lcm d / d i)
  have hdiv : d i ∣ Finset.univ.lcm d := Finset.dvd_lcm (Finset.mem_univ i)
  exact ⟨Q, by rw [hQ, hdeg, ← pow_mul, Nat.mul_div_cancel' hdiv], heval⟩

public theorem syncOp_iterate_apply (φ : Fin g → AddPolyModule p Ω) (c : Fin g → ℕ)
    (x : Fin g → Ω) (n : ℕ) (i : Fin g) :
    (syncOp φ c)^[n] x i = (φ i).act (X ^ (c i * n)) (x i) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, Nat.mul_zero, pow_zero, AddPolyModule.act, map_one]
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', syncOp, ih, Nat.mul_succ, Nat.add_comm, pow_add]
    simp only [AddPolyModule.act, map_mul]
    rfl

variable [Fact p.Prime]

private theorem remainder_action (φ : AddPolyModule p Ω) (x : Ω)
    (a b : (ZMod p)[X]) (ha : φ.act a x = 0) :
    φ.act (b % a) x = φ.act b x := by
  conv_rhs => rw [← EuclideanDomain.mod_add_div' b a]
  simp only [AddPolyModule.act, map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply]
  rw [show (aeval φ.T a) x = 0 from ha, map_zero, add_zero]

private theorem finite_orbit_of_torsion (φ : Fin g → AddPolyModule p Ω)
    (c : Fin g → ℕ) (x : Fin g → Ω) (h : IsTorsion φ x) :
    (Set.range fun n : ℕ => (syncOp φ c)^[n] x).Finite := by
  obtain ⟨a, ha, hx⟩ := h
  let V := degreeLT (ZMod p) a.natDegree
  let : Finite V := Finite.of_injective _ (degreeLTEquiv (ZMod p) a.natDegree).injective
  let f : (Fin g → V) → Fin g → Ω := fun r i => (φ i).act (r i).val (x i)
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨n, rfl⟩
  have hrem (i : Fin g) : (X ^ (c i * n) % a) ∈ V :=
    mem_degreeLT.mpr ((degree_mod_lt _ ha).trans_le degree_le_natDegree)
  refine ⟨fun i => ⟨_, hrem i⟩, ?_⟩
  funext i
  exact (remainder_action (φ i) (x i) a (X ^ (c i * n)) (hx i)).trans
    (syncOp_iterate_apply φ c x n i).symm

private theorem torsion_of_finite_orbit (φ : Fin g → AddPolyModule p Ω)
    (c : Fin g → ℕ) (hc : ∀ i, 0 < c i) (x : Fin g → Ω)
    (h : (Set.range fun n : ℕ => (syncOp φ c)^[n] x).Finite) :
    IsTorsion φ x := by
  classical
  let orbit := fun n : ℕ => (syncOp φ c)^[n] x
  let : Fintype (Set.range orbit) := h.fintype
  obtain ⟨n, m, hnm, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n => (⟨orbit n, n, rfl⟩ : Set.range orbit))
  have hxy : orbit n = orbit m := congrArg Subtype.val heq
  let a : Fin g → (ZMod p)[X] := fun i => X ^ (c i * n) - X ^ (c i * m)
  have ha (i : Fin g) : a i ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have he' := congrArg natDegree he
    rw [natDegree_X_pow, natDegree_X_pow] at he'
    exact hnm (Nat.mul_left_cancel (hc i) he')
  have hkill (i : Fin g) : (φ i).act (a i) (x i) = 0 := by
    have he := congrFun hxy i
    unfold orbit at he
    rw [syncOp_iterate_apply, syncOp_iterate_apply] at he
    unfold a
    rw [AddPolyModule.act, map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact he
  refine ⟨∏ i, a i, Finset.prod_ne_zero_iff.mpr (fun i _ => ha i), fun i => ?_⟩
  obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
  rw [hb, mul_comm, AddPolyModule.act, map_mul, Module.End.mul_apply,
    show (aeval (φ i).T (a i)) (x i) = 0 from hkill i, map_zero]

/-- A common annihilator is equivalent to finiteness of the synchronized orbit. -/
public theorem sec2_torsion_iff_finite_orbit_proved {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω]
    [Algebra (ZMod p) Ω] {g : ℕ} (φ : Fin g → AddPolyModule p Ω) (c : Fin g → ℕ)
    (hc : ∀ i, 0 < c i) (x : Fin g → Ω) :
    IsTorsion φ x ↔ (Set.range fun n : ℕ => (syncOp φ c)^[n] x).Finite :=
  ⟨finite_orbit_of_torsion φ c x, torsion_of_finite_orbit φ c hc x⟩

end DrinfeldMM
