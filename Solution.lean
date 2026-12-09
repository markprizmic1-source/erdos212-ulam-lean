module

public import Erdos212Ulam

/-!
# Proofs of the statements in `Challenge.lean`

The proofs are in `Erdos212Ulam/Basic.lean`. The unconditional core is
`Erdos212.interior_zeroSet_eq_empty`: the zero set of a nonzero real polynomial in two variables has
empty interior.
-/

@[expose] public section

open Set

namespace Erdos212

theorem erdos_212.variants.not_of_notZariskiDense (h : NotZariskiDense) :
    ¬ ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast :=
  not_erdos_212_of_notZariskiDense h

theorem erdos_212.variants.not_of_notZariskiDenseWeak (h : NotZariskiDenseWeak) :
    ¬ ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast :=
  not_erdos_212_of_notZariskiDenseWeak h

end Erdos212
