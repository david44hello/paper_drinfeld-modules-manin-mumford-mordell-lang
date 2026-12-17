-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldMM.Defs
public import DrinfeldMM.Proofs.Orbit
public import DrinfeldMM.Proofs.Denis
public import DrinfeldMM.Proofs.Density
public import DrinfeldMM.Proofs.Arith
public import DrinfeldMM.Proofs.Exponents
public import DrinfeldMM.Proofs.TwoTuples
public import DrinfeldMM.Proofs.ArtinSchreier
public import DrinfeldMM.Proofs.PairSpan
public import DrinfeldMM.Proofs.ProductDensity
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Statements proved in this folder

One theorem per formalized claim of the paper. Section numbers refer to the paper.
-/

@[expose] public section

open Polynomial

namespace DrinfeldMM

/-- §1.1: `τR = t²τ + (t + t²)τ² + τ³ = P²τ`, where powers mean composition and `τ` is squaring,
in every commutative ring of characteristic two with `s² = t`. -/
theorem sec1_1_denis_identity {k : Type*} [CommRing k] [CharP k 2] (s t : k) (hst : s ^ 2 = t)
    (y : k) :
    (denisR s t y) ^ 2 = t ^ 2 * y ^ 2 + (t + t ^ 2) * y ^ 4 + y ^ 8 ∧
      t ^ 2 * y ^ 2 + (t + t ^ 2) * y ^ 4 + y ^ 8 = denisP t (denisP t (y ^ 2)) :=
  sec1_1_denis_identity_proved s t hst y

/-- §1.1: any `R`-torsion point `y` gives a `(P, R)`-torsion point `(y², y)`. -/
theorem sec1_1_denis_torsion {Ω : Type*} [Field Ω] [Algebra (ZMod 2) Ω] (s t : Ω)
    (hst : s ^ 2 = t) (y : Ω) (hy : IsTorsion ![denisRModule s t] ![y]) :
    IsTorsion ![denisPModule t, denisRModule s t] ![y ^ 2, y] :=
  sec1_1_denis_torsion_proved s t hst y hy

/-- §1.1: the curve `x = y²` is stable for `(P², R)`. In equation (1) for `(P, R)` the degrees
in Frobenius are `d = (1, 2)`, so `D = 2` and `c = (2, 1)`. -/
theorem sec1_1_denis_stable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra (ZMod 2) Ω]
    (s t : Ω) (hst : s ^ 2 = t) :
    syncOp ![denisPModule t, denisRModule s t] ![2, 1] '' denisCurve Ω = denisCurve Ω :=
  sec1_1_denis_stable_proved s t hst

/-- §1.1: the curve `x = y²` contains a Zariski dense set of torsion points: every polynomial
vanishing at its `(P, R)`-torsion points vanishes on the whole curve. -/
theorem sec1_1_denis_dense_torsion {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra (ZMod 2) Ω]
    (s t : Ω) (hst : s ^ 2 = t) (ht : t ≠ 0) (F : MvPolynomial (Fin 2) Ω)
    (hF : ∀ y : Ω, IsTorsion ![denisPModule t, denisRModule s t] ![y ^ 2, y] →
      MvPolynomial.eval ![y ^ 2, y] F = 0) (y : Ω) :
    MvPolynomial.eval ![y ^ 2, y] F = 0 :=
  sec1_1_denis_dense_torsion_proved s t hst ht F hF y

/-- §1.1: the curve `x = y²` is not stable for `(P, R)`: its image is not contained in it. -/
theorem sec1_1_denis_not_stable {Ω : Type*} [Field Ω] [Infinite Ω] [Algebra (ZMod 2) Ω]
    (s t : Ω) :
    ¬ syncOp ![denisPModule t, denisRModule s t] ![1, 1] '' denisCurve Ω ⊆ denisCurve Ω :=
  sec1_1_denis_not_stable_proved s t

/-- Equation (1) and §1.2: if `deg φ_{i,t} = p^{d_i}`, `D = lcm_i d_i` and `c_i = D / d_i`, then
`φ_{i, t^{c_i}}` is a polynomial of degree `p^D` for every `i`. -/
theorem eq1_degree_sync {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (ZMod p) Ω]
    {g : ℕ} (φ : Fin g → AddPolyModule p Ω) (d : Fin g → ℕ) (hd : ∀ i, 0 < d i)
    (hdeg : ∀ i, (φ i).poly.natDegree = p ^ d i) (i : Fin g) :
    ∃ Q : Ω[X], Q.natDegree = p ^ (Finset.univ.lcm d) ∧
      ∀ x, (φ i).act (X ^ (Finset.univ.lcm d / d i)) x = Q.eval x :=
  eq1_degree_sync_proved φ d hd hdeg i

/-- Lemma 2.1, proof: for nonconstant `f ∈ 𝔽_p[t]` and `n > 0`, `f^{n c_i} = f^{n c_j p^a}`
holds exactly when `c_i = c_j p^a`; the condition does not depend on `f` or `n`. -/
theorem lemma_2_1_exponent_criterion {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X])
    (hf : 0 < f.natDegree) (n : ℕ) (hn : 0 < n) (ci cj a : ℕ) :
    f ^ (n * ci) = f ^ (n * (cj * p ^ a)) ↔ ci = cj * p ^ a :=
  lemma_2_1_exponent_criterion_proved f hf n hn ci cj a

/-- §2: a point is torsion exactly when its orbit under `S = (φ_{i, t^{c_i}})_i` is finite
(here for every tuple of positive exponents `c_i`, in particular `c_i = D / d_i`). -/
theorem sec2_torsion_iff_finite_orbit {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω]
    [Algebra (ZMod p) Ω] {g : ℕ} (φ : Fin g → AddPolyModule p Ω) (c : Fin g → ℕ)
    (hc : ∀ i, 0 < c i) (x : Fin g → Ω) :
    IsTorsion φ x ↔ (Set.range fun n : ℕ => (syncOp φ c)^[n] x).Finite :=
  sec2_torsion_iff_finite_orbit_proved φ c hc x

/-- §2: stable connected subgroups have dense torsion; here for the whole group `G = Ω^g`:
over an algebraically closed field, every polynomial vanishing at all torsion points of `Ω^g` is
zero. -/
theorem sec2_dense_torsion_product {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    [Algebra (ZMod p) Ω] {g : ℕ} (φ : Fin g → AddPolyModule p Ω) (F : MvPolynomial (Fin g) Ω)
    (hF : ∀ x : Fin g → Ω, IsTorsion φ x → MvPolynomial.eval x F = 0) :
    F = 0 :=
  sec2_dense_torsion_product_proved φ F hF

/-- Equation (3): with `e = [E : E_i] e_i`, `d_i = e_i m_i`, `D = d_i c_i` and `D ∣ b e`,
one has `b [E : E_i] = (b e / D) c_i m_i`. -/
theorem eq3_exponent_identity (b e D eEi ei di mi ci : ℕ) (hE : e = eEi * ei)
    (hd : di = ei * mi) (hc : D = di * ci) (hD : D ∣ b * e) (hDpos : 0 < D) :
    b * eEi = b * e / D * ci * mi :=
  eq3_exponent_identity_proved b e D eEi ei di mi ci hE hd hc hD hDpos

/-- Lemma 4.1, proof: for `|k| = p^h > 5` the exponents `±p^j` (`0 ≤ j < h`) are distinct
modulo `|k| - 1`. -/
theorem lemma_4_1_exponents_distinct (p h : ℕ) [Fact p.Prime] (hk : 5 < p ^ h) :
    Function.Injective fun js : Fin h × Bool =>
      (((if js.2 then 1 else -1 : ℤ) * (p : ℤ) ^ (js.1 : ℕ) : ℤ) : ZMod (p ^ h - 1)) :=
  lemma_4_1_exponents_distinct_proved p h hk

/-- Lemma 4.1, proof: for a finite field `k` with `|k| > 5` the pairs `(u - 1, u⁻¹ - 1)`,
`u ∈ k^×`, span `k²` additively. -/
theorem lemma_4_1_pair_span {k : Type*} [Field k] [Fintype k] (hk : 5 < Fintype.card k) :
    AddSubgroup.closure (Set.range fun u : kˣ => ((u : k) - 1, (u⁻¹ : kˣ) - (1 : k))) = ⊤ :=
  lemma_4_1_pair_span_proved hk

/-- Equation (16): for a separable additive polynomial `L` of degree `p^n` over an algebraically
closed field there is an `𝔽_p`-space `V` of scalars of dimension `n` such that for each `a ∈ V` an
additive polynomial `R` satisfies `R(x)^p - R(x) = a L(x)`. In §9.1, `L = φ_{i,t^k}` and
`n = k d_i`. -/
theorem eq16_artin_schreier_space {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    [Algebra (ZMod p) Ω] (L : Ω[X]) (hadd : ∀ x y, L.eval (x + y) = L.eval x + L.eval y)
    (hsep : L.Separable) (n : ℕ) (hdeg : L.natDegree = p ^ n) :
    ∃ V : Submodule (ZMod p) Ω, Module.finrank (ZMod p) V = n ∧
      ∀ a ∈ V, ∃ R : Ω[X], (∀ x y, R.eval (x + y) = R.eval x + R.eval y) ∧
        ∀ x, R.eval x ^ p - R.eval x = a * L.eval x :=
  eq16_artin_schreier_space_proved L hadd hsep n hdeg

/-- §9.1, counting pairs: if `(p² - 1) ∑_j |W_j| < |V|` for finitely many `𝔽_p`-subspaces `W_j`
of a finite `𝔽_p`-space `V`, there are two vectors all of whose nonzero `𝔽_p`-linear combinations
avoid every `W_j`. -/
theorem sec9_1_two_tuples {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] {J : Type*} [Fintype J] (W : J → Submodule (ZMod p) V)
    (hcount : (p ^ 2 - 1) * ∑ j, Nat.card (W j) < Nat.card V) :
    ∃ u v : V, ∀ α β : ZMod p, (α, β) ≠ 0 → ∀ j, α • u + β • v ∉ W j :=
  sec9_1_two_tuples_proved W hcount

/-- §9.1: for a pole order `m` prime to `p` there are integers `a, b` with `pa - mb = 1` and
`1 ≤ b < p`. -/
theorem sec9_1_uniformizer_exponents (p m : ℕ) [Fact p.Prime] (hm : ¬ p ∣ m) :
    ∃ a : ℤ, ∃ b : ℕ, 1 ≤ b ∧ b < p ∧ (p : ℤ) * a - (m : ℤ) * b = 1 :=
  sec9_1_uniformizer_exponents_proved p m hm

end DrinfeldMM
