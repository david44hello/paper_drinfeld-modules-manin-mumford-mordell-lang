-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldMM.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Inductions

/-!
# Density of torsion on the coordinate product

If the torsion set in a factor were finite, both T and T minus the identity
would permute that set. But the polynomial representing T, divided by X,
takes both values zero and one. The corresponding points would both have to
be zero. This argument does not require separability of T.
-/

open Polynomial

namespace DrinfeldMM

variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (ZMod p) Ω]

private def torsionSet (φ : AddPolyModule p Ω) : Set Ω :=
  {x | ∃ a : (ZMod p)[X], a ≠ 0 ∧ φ.act a x = 0}

private theorem kernel_trivial_of_finite (φ : AddPolyModule p Ω)
    (hfin : (torsionSet φ).Finite) (a : (ZMod p)[X]) (ha : a ≠ 0)
    (hs : Function.Surjective (φ.act a)) (x : Ω) (hx : φ.act a x = 0) : x = 0 := by
  have mul (b c : (ZMod p)[X]) (y : Ω) : φ.act (b * c) y = φ.act b (φ.act c y) := by
    rw [AddPolyModule.act, map_mul]
    rfl
  have stable (y : Ω) (hy : y ∈ torsionSet φ) : φ.act a y ∈ torsionSet φ := by
    obtain ⟨b, hb, he⟩ := hy
    exact ⟨b, hb, by rw [← mul, mul_comm, mul, he, map_zero]⟩
  let f : torsionSet φ → torsionSet φ := fun y => ⟨φ.act a y, stable y y.property⟩
  have onto : Function.Surjective f := by
    rintro ⟨y, b, hb, he⟩
    obtain ⟨z, rfl⟩ := hs y
    have hz : z ∈ torsionSet φ := ⟨b * a, mul_ne_zero hb ha, by rw [mul, he]⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have : Finite (torsionSet φ) := hfin.to_subtype
  have inj := Finite.injective_iff_surjective.mpr onto
  have he : f ⟨x, a, ha, hx⟩ = f ⟨0, a, ha, map_zero _⟩ :=
    Subtype.ext (hx.trans (map_zero _).symm)
  exact congrArg Subtype.val (inj he)

private theorem infinite_torsion [IsAlgClosed Ω] (φ : AddPolyModule p Ω) :
    (torsionSet φ).Infinite := by
  intro hfin
  have hd := φ.two_le_natDegree
  have hT : Function.Surjective (φ.act X) := by
    intro y
    obtain ⟨x, hx⟩ := IsAlgClosed.eval_surjective (p := φ.poly) (by omega) y
    exact ⟨x, by rw [AddPolyModule.act, aeval_X, φ.T_eq_eval]; exact hx⟩
  have hdiff : Function.Surjective (φ.act (X - 1)) := by
    have hdeg : (φ.poly - X).natDegree ≠ 0 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X]; exact hd)]
      omega
    intro y
    obtain ⟨x, hx⟩ := IsAlgClosed.eval_surjective hdeg y
    change (φ.poly - X).eval x = y at hx
    rw [eval_sub, eval_X] at hx
    refine ⟨x, ?_⟩
    rw [AddPolyModule.act, map_sub, aeval_X, map_one, LinearMap.sub_apply, φ.T_eq_eval]
    exact hx
  have hnonzero : (X - 1 : (ZMod p)[X]) ≠ 0 := by
    simpa using (X_pow_sub_C_ne_zero (R := ZMod p) (n := 1) (by decide) 1)
  have hz : φ.poly.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, ← φ.T_eq_eval, map_zero]
  have hx (x : Ω) : φ.T x = φ.poly.divX.eval x * x := by
    have he := divX_mul_X_add φ.poly
    rw [hz, map_zero, add_zero] at he
    have h := congrArg (eval x) he
    rw [eval_mul, eval_X] at h
    exact (φ.T_eq_eval x).trans h.symm
  have hq : Function.Surjective φ.poly.divX.eval := by
    apply IsAlgClosed.eval_surjective
    rw [natDegree_divX_eq_natDegree_tsub_one]
    omega
  obtain ⟨u, hu⟩ := hq 0
  obtain ⟨v, hv⟩ := hq 1
  change φ.poly.divX.eval u = 0 at hu
  change φ.poly.divX.eval v = 1 at hv
  have hu0 := kernel_trivial_of_finite φ hfin X X_ne_zero hT u (by
    rw [AddPolyModule.act, aeval_X, hx, hu, zero_mul])
  have hv0 := kernel_trivial_of_finite φ hfin (X - 1) hnonzero hdiff v (by
    rw [AddPolyModule.act, map_sub, aeval_X, map_one, LinearMap.sub_apply, hx, hv, one_mul]
    exact sub_self v)
  exact zero_ne_one (hu.symm.trans ((congrArg φ.poly.divX.eval (hu0.trans hv0.symm)).trans hv))

private theorem joint_torsion {g : ℕ} (φ : Fin g → AddPolyModule p Ω) (x : Fin g → Ω)
    (hx : ∀ i, x i ∈ torsionSet (φ i)) : IsTorsion φ x := by
  classical
  choose a ha he using (show ∀ i, ∃ b : (ZMod p)[X],
    b ≠ 0 ∧ (φ i).act b (x i) = 0 from hx)
  refine ⟨∏ i, a i, Finset.prod_ne_zero_iff.mpr (fun i _ => ha i), fun i => ?_⟩
  obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
  rw [hb, mul_comm, AddPolyModule.act, map_mul, Module.End.mul_apply,
    show (aeval (φ i).T (a i)) (x i) = 0 from he i, map_zero]

/-- The product of the one-dimensional torsion sets is Zariski dense. -/
public theorem sec2_dense_torsion_product_proved {p : ℕ} [Fact p.Prime] {Ω : Type*}
    [Field Ω] [IsAlgClosed Ω] [Algebra (ZMod p) Ω] {g : ℕ}
    (φ : Fin g → AddPolyModule p Ω) (F : MvPolynomial (Fin g) Ω)
    (hF : ∀ x : Fin g → Ω, IsTorsion φ x → MvPolynomial.eval x F = 0) :
    F = 0 := by
  apply MvPolynomial.funext_set (fun i => torsionSet (φ i)) (fun i => infinite_torsion (φ i))
  intro x hx
  rw [map_zero]
  exact hF x (joint_torsion φ x (fun i => hx i (Set.mem_univ i)))

end DrinfeldMM
