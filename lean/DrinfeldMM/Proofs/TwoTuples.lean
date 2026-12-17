-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldMM.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Units

/-! # Avoiding the bad subspaces in the covering construction -/

namespace DrinfeldMM

/-- For any fixed first vector, avoid every translate of a bad space
by a scalar multiple of this vector. Setting the vector to zero gives
the first choice, and using it again gives the second. -/
private theorem avoid_translates {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    {J : Type*} [Fintype J] (W : J → Submodule (ZMod p) V)
    (hc : p * ∑ j, Nat.card (W j) < Nat.card V) (u : V) :
    ∃ v : V, ∀ a : ZMod p, ∀ j, v - a • u ∉ W j := by
  let f : (ZMod p × (Σ j, ↥(W j))) → V := fun z => z.2.2.val + z.1 • u
  have small : Nat.card (ZMod p × (Σ j, ↥(W j))) < Nat.card V := by
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_sigma]
    exact hc
  have ns : ¬ Function.Surjective f :=
    fun h => small.not_ge (Nat.card_le_card_of_surjective f h)
  obtain ⟨v, hv⟩ := not_forall.mp ns
  refine ⟨v, fun a j h => hv ?_⟩
  exact ⟨⟨a, j, ⟨_, h⟩⟩, sub_add_cancel _ _⟩

/-- Two vectors such that every nontrivial combination avoids each bad subspace. -/
public theorem sec9_1_two_tuples_proved {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] {J : Type*} [Fintype J] (W : J → Submodule (ZMod p) V)
    (hcount : (p ^ 2 - 1) * ∑ j, Nat.card (W j) < Nat.card V) :
    ∃ u v : V, ∀ α β : ZMod p, (α, β) ≠ 0 → ∀ j, α • u + β • v ∉ W j := by
  have hp := (Fact.out : p.Prime).two_le
  have hle : p ≤ p ^ 2 - 1 := by
    rw [pow_two]
    have := Nat.mul_le_mul_right p hp
    omega
  have hc := lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hcount
  obtain ⟨u, hu⟩ := avoid_translates W hc 0
  obtain ⟨v, hv⟩ := avoid_translates W hc u
  refine ⟨u, v, fun α β hne j h => ?_⟩
  by_cases hb : β = 0
  · have ha : α ≠ 0 := fun ha => hne (Prod.ext ha hb)
    rw [hb, zero_smul, add_zero] at h
    have hmem := (W j).smul_mem α⁻¹ h
    rw [inv_smul_smul₀ ha] at hmem
    exact hu 0 j (by simpa using hmem)
  · have hmem := (W j).smul_mem β⁻¹ h
    rw [smul_add, smul_smul, inv_smul_smul₀ hb, add_comm] at hmem
    exact hv (-(β⁻¹ * α)) j (by rw [neg_smul, sub_neg_eq_add]; exact hmem)

end DrinfeldMM
