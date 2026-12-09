module

public import Mathlib

/-!
# Erdős Problem 212 (the Erdős–Ulam problem) from the non-Zariski-density of rational-distance sets

Erdős Problem 212 asks whether there is a dense subset of the plane in which all pairwise distances
are rational. formal-conjectures records it as `Erdos212.erdos_212` (open), with the plane written
as `ℂ`.

T. Tao (blog post, 20 December 2014) and J. Shaffaf (Discrete Comput. Geom. 60 (2018)) showed that
the Bombieri–Lang conjecture for surfaces of general type implies that rational-distance sets are not
Zariski dense: each lies in the zero set of a nonzero real polynomial in two variables. This file
states that this property, `Erdos212.NotZariskiDense`, implies the negative answer to Erdős Problem
212, and that the weaker property `Erdos212.NotZariskiDenseWeak`, required only for countable
rational-distance sets whose closure has nonempty interior, suffices too.

The conclusion of both theorems is the negation of the statement of `Erdos212.erdos_212` in
formal-conjectures (commit bac2f2e7484f4ad64ce293add671dfa4774ba5ac), word for word. The hypotheses
are not proved here: they are what the Bombieri–Lang conjecture gives.
-/

@[expose] public section

open Set

namespace Erdos212

/-- `u` is a rational-distance set: all pairwise distances are rational. -/
def IsRationalDistanceSet (u : Set ℂ) : Prop :=
  u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range (Rat.cast : ℚ → ℝ)

/-- The real coordinates `(Re z, Im z)` of `z : ℂ`. -/
def coords (z : ℂ) : Fin 2 → ℝ := ![z.re, z.im]

/-- Every rational-distance set lies in the zero set of a nonzero real polynomial in two
variables. -/
def NotZariskiDense : Prop :=
  ∀ u : Set ℂ, IsRationalDistanceSet u →
    ∃ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 ∧ ∀ z ∈ u, MvPolynomial.eval (coords z) p = 0

/-- Every countable rational-distance set whose closure has nonempty interior lies in the zero set
of a nonzero real polynomial in two variables. -/
def NotZariskiDenseWeak : Prop :=
  ∀ u : Set ℂ, u.Countable → IsRationalDistanceSet u → (interior (closure u)).Nonempty →
    ∃ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 ∧ ∀ z ∈ u, MvPolynomial.eval (coords z) p = 0

/-- **Erdős Problem 212, negative answer, from `NotZariskiDense`.** If rational-distance sets are
not Zariski dense, then no dense subset of the plane has all pairwise distances rational. -/
theorem erdos_212.variants.not_of_notZariskiDense (h : NotZariskiDense) :
    ¬ ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast := by
  sorry

/-- **Erdős Problem 212, negative answer, from `NotZariskiDenseWeak`.** -/
theorem erdos_212.variants.not_of_notZariskiDenseWeak (h : NotZariskiDenseWeak) :
    ¬ ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast := by
  sorry

end Erdos212
