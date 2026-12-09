# Erdős Problem 212 (Erdős–Ulam) from the non-Zariski-density of rational-distance sets (Lean 4)

Erdős Problem 212 asks whether a dense subset of the plane can have all pairwise distances rational
(formal-conjectures: `Erdos212.erdos_212`, open). T. Tao (2014) and J. Shaffaf (2018) showed that the
Bombieri–Lang conjecture implies that every rational-distance set lies in the zero set of a nonzero
real polynomial in two variables. This repository proves in Lean 4 that this property implies the
negative answer:

| Theorem (in `Challenge.lean` / `Solution.lean`) | Hypothesis |
|---|---|
| `Erdos212.erdos_212.variants.not_of_notZariskiDense` | every rational-distance set lies on a nonzero real polynomial's zero set |
| `Erdos212.erdos_212.variants.not_of_notZariskiDenseWeak` | the same, only for countable rational-distance sets whose closure has nonempty interior |

The conclusion of both is `¬ ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast`,
the negation of the formal-conjectures statement word for word (commit
`bac2f2e7484f4ad64ce293add671dfa4774ba5ac`).

**What is and is not proved.** The hypotheses carry all of the depth. What is formalized is the
elementary step: the zero set of a nonzero real polynomial in two variables has empty interior
(`Erdos212.interior_zeroSet_eq_empty`), so under the hypothesis every rational-distance set is
nowhere dense, and none is dense. The Bombieri–Lang conjecture and the step from it to the
hypothesis are not formalized; Mathlib cannot yet state "surface of general type".

## Build

```
lake exe cache get
lake build
```

Lean `v4.36.0`, Mathlib `v4.36.0`. `#print axioms` for both theorems gives
`[propext, Classical.choice, Quot.sound]`.

## License

MIT. See `LICENSE`.
