-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldMM.Defs
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Artin–Schreier equations associated to a separable additive polynomial

Interpolate on a basis of the kernel using the powers of Frobenius of
exponents 0 through n - 1. Injectivity follows by counting roots, so every
assignment of prime-field values is attained. Taking the p-th power minus the
interpolant produces a scalar multiple of the original polynomial.
-/

open Polynomial

namespace DrinfeldMM.ArtinSchreier

variable {p n : ℕ} {Ω : Type*} [Field Ω]

private noncomputable def interp (p : ℕ) (c : Fin n → Ω) : Ω[X] :=
  ∑ i, C (c i) * X ^ (p ^ i.val)

private theorem interp_add (c d : Fin n → Ω) :
    interp p (c + d) = interp p c + interp p d := by
  simp only [interp, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private theorem interp_degree (hp : 2 ≤ p) (c : Fin n → Ω) :
    (interp p c).natDegree < p ^ n ∧ p * (interp p c).natDegree ≤ p ^ n := by
  cases n with
  | zero => simp [interp]
  | succ n =>
    have h : (interp p c).natDegree ≤ p ^ n := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_X_pow]
      exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ i.isLt)
    exact ⟨h.trans_lt (Nat.pow_lt_pow_right hp (Nat.lt_succ_self _)),
      (Nat.mul_le_mul_left _ h).trans_eq (pow_succ' _ _).symm⟩

private theorem coeff_interp (hp : 2 ≤ p) (c : Fin n → Ω) (i : Fin n) :
    (interp p c).coeff (p ^ i.val) = c i := by
  classical
  rw [interp, finsetSum_coeff, Finset.sum_eq_single i]
  · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
  · intro j _ hji
    have hne : p ^ i.val ≠ p ^ j.val :=
      fun he => hji (Fin.ext (Nat.pow_right_injective hp he.symm))
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne, mul_zero]
  · simp

private noncomputable def matrixEval (p : ℕ) (b : Fin n → Ω) :
    (Fin n → Ω) →ₗ[Ω] (Fin n → Ω) where
  toFun c i := (interp p c).eval (b i)
  map_add' := by
    intro c d
    funext i
    exact (congrArg (eval (b i)) (interp_add c d)).trans eval_add
  map_smul' := by
    intro a c
    funext i
    simp only [interp, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, eval_finsetSum,
      eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum, mul_assoc]

variable [Fact p.Prime] [Algebra (ZMod p) Ω]

omit [Algebra (ZMod p) Ω] in
private theorem interp_eval_add [CharP Ω p] (c : Fin n → Ω) (x y : Ω) :
    (interp p c).eval (x + y) = (interp p c).eval x + (interp p c).eval y := by
  simp only [interp, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, add_pow_char_pow,
    mul_add, Finset.sum_add_distrib]

/-- Vanishing on a basis suffices for an additive function. -/
private theorem vanishes_on_space (K : Submodule (ZMod p) Ω)
    (b : Module.Basis (Fin n) (ZMod p) K) (f : Ω → Ω)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hb : ∀ i, f (b i) = 0) :
    ∀ x : K, f x = 0 := by
  let F := ((AddMonoidHom.mk' f hadd).toZModLinearMap p).comp K.subtype
  have h : F = 0 := b.ext (fun i => hb i)
  exact fun x => DFunLike.congr_fun h x

private theorem matrix_injective [CharP Ω p] (K : Submodule (ZMod p) Ω)
    [Fintype K] (hcard : Fintype.card K = p ^ n)
    (b : Module.Basis (Fin n) (ZMod p) K) :
    Function.Injective (matrixEval p (fun i => (b i : Ω))) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  have hp := (Fact.out : p.Prime).two_le
  have hzero : interp p c = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun x : K => (x : Ω))
      Subtype.val_injective
    · exact vanishes_on_space K b (fun x => (interp p c).eval x) (interp_eval_add c)
        (fun i => congrFun hc i)
    · rw [hcard]
      exact (interp_degree hp c).1
  funext i
  rw [← coeff_interp hp c i, hzero, coeff_zero, Pi.zero_apply]

private theorem scalar_multiple [IsAlgClosed Ω] {L Q : Ω[X]} (hsep : L.Separable)
    (hdeg : Q.natDegree ≤ L.natDegree) (hvan : ∀ x, L.eval x = 0 → Q.eval x = 0) :
    ∃ a : Ω, Q = C a * L := by
  by_cases hQ : Q = 0
  · exact ⟨0, by simp [hQ]⟩
  have hdiv : L ∣ Q := by
    apply (IsAlgClosed.splits L).dvd_of_roots_le_roots hsep.ne_zero
    apply (Multiset.le_iff_subset (nodup_roots hsep)).mpr
    intro x hx
    exact (mem_roots hQ).mpr (hvan x ((mem_roots hsep.ne_zero).mp hx))
  obtain ⟨r, rfl⟩ := hdiv
  rw [natDegree_mul hsep.ne_zero (right_ne_zero_of_mul hQ)] at hdeg
  have h : r.natDegree = 0 := by omega
  exact ⟨r.coeff 0, by rw [← eq_C_of_natDegree_eq_zero h, mul_comm]⟩

private theorem kernel_space [IsAlgClosed Ω] (L : Ω[X]) (hsep : L.Separable)
    (hadd : ∀ x y, L.eval (x + y) = L.eval x + L.eval y) (hdeg : L.natDegree = p ^ n) :
    ∃ K : Submodule (ZMod p) Ω, (∀ x, x ∈ K ↔ L.eval x = 0) ∧
      Finite K ∧ Nat.card K = p ^ n := by
  let K := ((AddMonoidHom.mk' (fun x => L.eval x) hadd).toZModLinearMap p).ker
  have hset : (K : Set Ω) = L.rootSet Ω := by
    ext x
    rw [mem_rootSet_of_ne hsep.ne_zero]
    rfl
  refine ⟨K, fun _ => Iff.rfl, ?_, ?_⟩
  · change Finite ↥(K : Set Ω)
    rw [hset]
    infer_instance
  · change Nat.card ↥(K : Set Ω) = _
    rw [hset, Nat.card_eq_fintype_card,
      card_rootSet_eq_natDegree hsep (IsAlgClosed.splits_domain L), hdeg]

private theorem interpolant_multiple [CharP Ω p] [IsAlgClosed Ω] (L : Ω[X])
    (hsep : L.Separable) (hdeg : L.natDegree = p ^ n) (K : Submodule (ZMod p) Ω)
    (hK : ∀ x, x ∈ K ↔ L.eval x = 0) (b : Module.Basis (Fin n) (ZMod p) K)
    (c : Fin n → Ω) (v : Fin n → ZMod p)
    (hc : ∀ i, (interp p c).eval (b i : Ω) = algebraMap (ZMod p) Ω (v i)) :
    ∃ a : Ω, interp p c ^ p - interp p c = C a * L := by
  refine scalar_multiple hsep ?_ ?_
  · apply (natDegree_sub_le _ _).trans
    rw [hdeg, natDegree_pow]
    have bound := interp_degree (Fact.out : p.Prime).two_le c
    exact max_le bound.2 bound.1.le
  · let f := fun x => (interp p c).eval x ^ p - (interp p c).eval x
    have hfa (x y : Ω) : f (x + y) = f x + f y := by
      unfold f
      rw [interp_eval_add, add_pow_char]
      abel
    have hfb (i : Fin n) : f (b i) = 0 := by
      unfold f
      rw [hc, ← map_pow, ZMod.pow_card, sub_self]
    intro x hx
    rw [eval_sub, eval_pow]
    exact vanishes_on_space K b f hfa hfb ⟨x, (hK x).mpr hx⟩

omit [Algebra (ZMod p) Ω] in
/-- An additive interpolant fixed by Frobenius as a polynomial is zero. -/
private theorem interp_fixed (c : Fin n → Ω) (h : interp p c ^ p = interp p c) :
    interp p c = 0 := by
  have hdeg := congrArg natDegree h
  rw [natDegree_pow] at hdeg
  have hd : (interp p c).natDegree = 0 := by
    by_contra hn
    have hp := (Fact.out : p.Prime).two_le
    have := Nat.mul_le_mul_right (interp p c).natDegree hp
    omega
  have hz : (interp p c).eval 0 = 0 := by
    have hp := (Fact.out : p.Prime).pos
    simp [interp, eval_finsetSum, zero_pow (Nat.pow_pos hp).ne']
  rw [eq_C_of_natDegree_eq_zero hd] at hz ⊢
  rw [eval_C] at hz
  rw [hz, map_zero]

private theorem build_space [CharP Ω p] [IsAlgClosed Ω] (L : Ω[X])
    (hsep : L.Separable) (hdeg : L.natDegree = p ^ n) (K : Submodule (ZMod p) Ω)
    [Fintype K] (hcard : Fintype.card K = p ^ n) (hK : ∀ x, x ∈ K ↔ L.eval x = 0)
    (b : Module.Basis (Fin n) (ZMod p) K) :
    ∃ V : Submodule (ZMod p) Ω, Module.finrank (ZMod p) V = n ∧
      ∀ a ∈ V, ∃ R : Ω[X], (∀ x y, R.eval (x + y) = R.eval x + R.eval y) ∧
        ∀ x, R.eval x ^ p - R.eval x = a * L.eval x := by
  let W := matrixEval p (fun i => (b i : Ω))
  have hi : Function.Injective W := matrix_injective K hcard b
  have onto := LinearMap.surjective_of_injective hi
  choose c hc using fun v : Fin n → ZMod p => onto (fun i => algebraMap (ZMod p) Ω (v i))
  have heval (v : Fin n → ZMod p) (i : Fin n) :
      (interp p (c v)).eval (b i : Ω) = algebraMap (ZMod p) Ω (v i) := congrFun (hc v) i
  choose a ha using fun v => interpolant_multiple L hsep hdeg K hK b (c v) v (heval v)
  have hadd (v w : Fin n → ZMod p) : a (v + w) = a v + a w := by
    have hcw : c (v + w) = c v + c w := by
      apply hi
      rw [map_add, hc, hc, hc]
      funext i
      simp
    apply C_injective
    apply mul_right_cancel₀ hsep.ne_zero
    rw [map_add, add_mul, ← ha, ← ha, ← ha, hcw, interp_add, add_pow_char]
    abel
  let A := (AddMonoidHom.mk' a hadd).toZModLinearMap p
  have hA : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change a v = 0 at hv
    have he := ha v
    rw [hv, map_zero, zero_mul, sub_eq_zero] at he
    have hzero := interp_fixed _ he
    funext i
    apply (algebraMap (ZMod p) Ω).injective
    rw [← heval, hzero, eval_zero, Pi.zero_apply, map_zero]
  refine ⟨A.range, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hA, Module.finrank_pi, Fintype.card_fin]
  · rintro _ ⟨v, rfl⟩
    refine ⟨interp p (c v), interp_eval_add _, fun x => ?_⟩
    have he := congrArg (eval x) (ha v)
    rw [eval_sub, eval_pow, eval_mul, eval_C] at he
    exact he

end DrinfeldMM.ArtinSchreier

namespace DrinfeldMM

open ArtinSchreier

/-- The scalar space in equation (16), with its exact dimension and
a polynomial witness for every element. -/
public theorem eq16_artin_schreier_space_proved {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω]
    [IsAlgClosed Ω] [Algebra (ZMod p) Ω] (L : Ω[X])
    (hadd : ∀ x y, L.eval (x + y) = L.eval x + L.eval y)
    (hsep : L.Separable) (n : ℕ) (hdeg : L.natDegree = p ^ n) :
    ∃ V : Submodule (ZMod p) Ω, Module.finrank (ZMod p) V = n ∧
      ∀ a ∈ V, ∃ R : Ω[X], (∀ x y, R.eval (x + y) = R.eval x + R.eval y) ∧
        ∀ x, R.eval x ^ p - R.eval x = a * L.eval x := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ZMod p) Ω).injective p
  obtain ⟨K, hK, hfinite, hcard⟩ := kernel_space L hsep hadd hdeg
  let : Fintype K := Fintype.ofFinite _
  have : Module.Finite (ZMod p) K := Module.Finite.of_finite
  have hdim : Module.finrank (ZMod p) K = n := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at hcard
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard
  rw [Nat.card_eq_fintype_card] at hcard
  exact build_space L hsep hdeg K hcard hK (Module.finBasisOfFinrankEq _ _ hdim)

end DrinfeldMM
