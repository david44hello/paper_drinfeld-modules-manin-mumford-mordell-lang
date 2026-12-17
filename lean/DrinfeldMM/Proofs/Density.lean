-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldMM.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.ComputeDegree

/-!
# Dense torsion on the Denis curve

The union of the kernels of the iterates of R is infinite. Otherwise R would
induce a surjection of a finite set onto itself while identifying two of its
points. Substitution along the graph then reduces density to a polynomial in
one variable.
-/

open Polynomial

namespace DrinfeldMM

private theorem infinite_iterated_kernel {Ω : Type*} [Zero Ω] (f : Ω → Ω)
    (h0 : f 0 = 0) (hs : Function.Surjective f) (hk : ∃ x, x ≠ 0 ∧ f x = 0) :
    {x | ∃ n : ℕ, f^[n] x = 0}.Infinite := by
  let K := {x | ∃ n : ℕ, f^[n] x = 0}
  have hf (x : Ω) (hx : x ∈ K) : f x ∈ K := by
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hn, h0]⟩
  let F : K → K := fun x => ⟨f x, hf _ x.property⟩
  have onto : Function.Surjective F := by
    rintro ⟨y, n, hn⟩
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨⟨x, n + 1, hn⟩, rfl⟩
  intro fin
  let : Finite K := fin.to_subtype
  have inj := Finite.injective_iff_surjective.mpr onto
  obtain ⟨x, hx, he⟩ := hk
  have h : F ⟨x, 1, he⟩ = F ⟨0, 0, rfl⟩ := Subtype.ext (he.trans h0.symm)
  exact hx (congrArg Subtype.val (inj h))

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω]

private theorem denis_infinite_kernel (s t : Ω) (ht : t ≠ 0) :
    {x | ∃ n : ℕ, (denisR s t)^[n] x = 0}.Infinite := by
  apply infinite_iterated_kernel _ (by simp [denisR])
  · intro y
    let Q := C t * X + C (s + t) * X ^ 2 + X ^ 4 - C y
    have hQ : Q.degree = 4 := by unfold Q; compute_degree!
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root Q (by rw [hQ]; decide)
    exact ⟨x, by simpa [IsRoot, Q, denisR, sub_eq_zero] using hx⟩
  · let Q := C t + C (s + t) * X + X ^ 3
    have hQ : Q.degree = 3 := by unfold Q; compute_degree!
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root Q (by rw [hQ]; decide)
    have h : t + (s + t) * x + x ^ 3 = 0 := by simpa [IsRoot, Q] using hx
    refine ⟨x, ?_, ?_⟩
    · rintro rfl
      exact ht (by simpa using h)
    · calc
        denisR s t x = (t + (s + t) * x + x ^ 3) * x := by unfold denisR; ring
        _ = 0 := by rw [h, zero_mul]

omit [IsAlgClosed Ω] in
private theorem graph_eval (F : MvPolynomial (Fin 2) Ω) (y : Ω) :
    (MvPolynomial.eval₂Hom C ![X ^ 2, X] F).eval y = MvPolynomial.eval ![y ^ 2, y] F := by
  have h : (evalRingHom y).comp (MvPolynomial.eval₂Hom C ![X ^ 2, X]) =
      MvPolynomial.eval ![y ^ 2, y] := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
      fin_cases i <;> simp
  exact DFunLike.congr_fun h F

variable [Algebra (ZMod 2) Ω]

omit [IsAlgClosed Ω] in
private theorem graph_torsion_of_iterate (s t : Ω) (hst : s ^ 2 = t) (y : Ω)
    (n : ℕ) (hy : (denisR s t)^[n] y = 0) :
    IsTorsion ![denisPModule t, denisRModule s t] ![y ^ 2, y] := by
  have hstep (x : Ω) : denisP t (denisP t (x ^ 2)) = (denisR s t x) ^ 2 := by
    unfold denisP denisR
    simp only [sq_add_of_algebra, mul_pow, hst]
    ring
  have hiter (m : ℕ) : (denisP t)^[2 * m] (y ^ 2) = ((denisR s t)^[m] y) ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih,
          Function.iterate_succ_apply' (denisR s t), ← hstep]
      rfl
  refine ⟨X ^ (2 * n), pow_ne_zero _ X_ne_zero, fun i => ?_⟩
  fin_cases i
  · change (denisPModule t).act (X ^ (2 * n)) (y ^ 2) = 0
    rw [AddPolyModule.act, aeval_X_pow, Module.End.pow_apply]
    exact (hiter n).trans (by rw [hy, zero_pow (by decide : 2 ≠ 0)])
  · change (denisRModule s t).act (X ^ (2 * n)) y = 0
    rw [AddPolyModule.act, aeval_X_pow, Module.End.pow_apply]
    change (denisR s t)^[2 * n] y = 0
    rw [two_mul, Function.iterate_add_apply, hy]
    exact Function.iterate_fixed (by simp [denisR] : denisR s t 0 = 0) n

/-- Every polynomial vanishing at all torsion points of the graph
vanishes on the entire graph. -/
public theorem sec1_1_denis_dense_torsion_proved {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    [Algebra (ZMod 2) Ω] (s t : Ω) (hst : s ^ 2 = t) (ht : t ≠ 0) (F : MvPolynomial (Fin 2) Ω)
    (hF : ∀ y : Ω, IsTorsion ![denisPModule t, denisRModule s t] ![y ^ 2, y] →
      MvPolynomial.eval ![y ^ 2, y] F = 0) (y : Ω) :
    MvPolynomial.eval ![y ^ 2, y] F = 0 := by
  let Q := MvPolynomial.eval₂Hom C ![X ^ 2, X] F
  have hzero : Q = 0 := by
    by_contra h
    apply denis_infinite_kernel s t ht
    apply (finite_setOfPred_isRoot h).subset
    rintro x ⟨n, hn⟩
    exact (graph_eval F x).trans (hF x (graph_torsion_of_iterate s t hst x n hn))
  rw [← graph_eval]
  exact (congrArg (eval y) hzero).trans eval_zero

end DrinfeldMM
