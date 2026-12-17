-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldMM.Defs
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp

/-!
# The additive span of the diagonal-scaling parameters

Pick two unordered pairs of nonzero elements of sum one. Their inverse sums
are distinct. Simultaneous scaling preserves equality of the sums and lets
the difference of inverse sums take any nonzero value. Swapping the two
coordinates is inversion of the unit parameter.
-/

namespace DrinfeldMM

variable {k : Type*} [Field k] [Fintype k]

private theorem outside_four (hk : 5 < Fintype.card k) (x y : k) :
    ∃ z : k, z ≠ 0 ∧ 1 - z ≠ 0 ∧ z ≠ x ∧ z ≠ y := by
  classical
  have small : ({0, 1, x, y} : Finset k).card ≤ 4 := by
    have h1 := Finset.card_insert_le (0 : k) {1, x, y}
    have h2 := Finset.card_insert_le (1 : k) {x, y}
    have h3 := Finset.card_insert_le x {y}
    rw [Finset.card_singleton] at h3
    omega
  have hmiss : ¬∀ z : k, z ∈ ({0, 1, x, y} : Finset k) := by
    intro h
    have he := Finset.card_le_card (show (Finset.univ : Finset k) ⊆ {0, 1, x, y}
      from fun z _ => h z)
    rw [Finset.card_univ] at he
    omega
  obtain ⟨z, hz⟩ := not_forall.mp hmiss
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  exact ⟨z, hz.1, sub_ne_zero.mpr (Ne.symm hz.2.1), hz.2.2⟩

private theorem inverse_gap (hk : 5 < Fintype.card k) :
    ∃ x y : k, x ≠ 0 ∧ 1 - x ≠ 0 ∧ y ≠ 0 ∧ 1 - y ≠ 0 ∧
      (x⁻¹ + (1 - x)⁻¹) - (y⁻¹ + (1 - y)⁻¹) ≠ 0 := by
  obtain ⟨x, hx, hx', _⟩ := outside_four hk 0 1
  obtain ⟨y, hy, hy', hne, hne'⟩ := outside_four hk x (1 - x)
  have inv_sum (u : k) (hu : u ≠ 0) (hu' : 1 - u ≠ 0) :
      u⁻¹ + (1 - u)⁻¹ = (u * (1 - u))⁻¹ := by
    field_simp
    ring
  refine ⟨x, y, hx, hx', hy, hy', ?_⟩
  rw [inv_sum x hx hx', inv_sum y hy hy', sub_ne_zero, Ne, inv_inj]
  intro he
  have hmul : (y - x) * (y - (1 - x)) = 0 := by
    calc
      _ = x * (1 - x) - y * (1 - y) := by ring
      _ = 0 := sub_eq_zero.mpr he
  exact (mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hne')) hmul

private theorem vertical (hk : 5 < Fintype.card k) (H : AddSubgroup (k × k))
    (hH : ∀ x : k, x ≠ 0 → (x - 1, x⁻¹ - 1) ∈ H) (a : k) : (0, a) ∈ H := by
  by_cases ha : a = 0
  · rw [ha]
    exact H.zero_mem
  obtain ⟨x, y, hx, hx', hy, hy', hgap⟩ := inverse_gap hk
  let δ := (x⁻¹ + (1 - x)⁻¹) - (y⁻¹ + (1 - y)⁻¹)
  let c := δ / a
  have hc : c ≠ 0 := div_ne_zero hgap ha
  have scaled : c⁻¹ * δ = a := by
    rw [show c = δ / a from rfl, inv_div, div_mul_cancel₀ _ hgap]
  have pair (u : k) (hu : u ≠ 0) (hu' : 1 - u ≠ 0) :
      (c - 2, c⁻¹ * (u⁻¹ + (1 - u)⁻¹) - 2) ∈ H := by
    have h := H.add_mem (hH _ (mul_ne_zero hc hu)) (hH _ (mul_ne_zero hc hu'))
    convert h using 1
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, mul_inv_rev] <;> ring
  have h := H.sub_mem (pair x hx hx') (pair y hy hy')
  convert h using 1
  apply Prod.ext
  · simp
  · simp only [Prod.snd_sub]
    rw [sub_sub_sub_cancel_right, ← mul_sub]
    exact scaled.symm

/-- The two additive coordinates are independent even in characteristic two. -/
public theorem lemma_4_1_pair_span_proved {k : Type*} [Field k] [Fintype k]
    (hk : 5 < Fintype.card k) :
    AddSubgroup.closure (Set.range fun u : kˣ => ((u : k) - 1, (u⁻¹ : kˣ) - (1 : k))) = ⊤ := by
  let H := AddSubgroup.closure (Set.range fun u : kˣ => ((u : k) - 1, (u⁻¹ : kˣ) - (1 : k)))
  have hH (x : k) (hx : x ≠ 0) : (x - 1, x⁻¹ - 1) ∈ H :=
    AddSubgroup.subset_closure ⟨Units.mk0 x hx, rfl⟩
  let swap : (k × k) →+ (k × k) := AddEquiv.prodComm.toAddMonoidHom
  have hswap (x : k) (hx : x ≠ 0) : (x - 1, x⁻¹ - 1) ∈ H.comap swap := by
    change (x⁻¹ - 1, x - 1) ∈ H
    simpa using hH _ (inv_ne_zero hx)
  apply top_unique
  rintro ⟨x, y⟩ _
  have hx : (x, 0) ∈ H := vertical hk (H.comap swap) hswap x
  have hy := vertical hk H hH y
  have he : (x, y) = (x, 0) + (0, y) := by ext <;> simp
  rw [he]
  exact H.add_mem hx hy

end DrinfeldMM
