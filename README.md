# Non-Freeness of the Weyl Algebra over Its Invariant Subalgebra (MathOverflow 459677)

Lean 4 and Mathlib (`v4.35.0-rc2`) formalization and companion 24-page AMS paper resolving
[MathOverflow question 459677](https://mathoverflow.net/questions/459677) (posed by `jg1896` on
December 3, 2023).

## Mathematical Summary

For a commutative ring `k` and integer `n >= 0`, let

```text
A_n(k) = k<x_1, ..., x_n, d_1, ..., d_n> / ([x_i, x_j], [d_i, d_j], [d_i, x_j] - delta_{ij})
```

denote the `n`-th Weyl algebra over `k`, and for a subgroup `G <= Aut_k(A_n(k))` of `k`-algebra
automorphisms let `A_n(k)^G = {a in A_n(k) : forall g in G, g(a) = a}` denote its invariant
subalgebra. Question 459677 asks whether, over an algebraically closed field `k` of characteristic
zero and for `n >= 1`, `A_n(k)` can be a finitely generated free left module over `A_n(k)^G` for
some nontrivial finite subgroup `G <= Aut_k(A_n(k))`, and in particular for the symmetric group
`S_n` acting by simultaneous coordinate permutations.

We give a complete negative resolution in full generality -- over every field `k` of characteristic
zero (without assuming algebraic closure), for every `n >= 1`, and for every nontrivial finite
subgroup `G <= Aut_k(A_n(k))` (without assuming the action is linear, symplectic, or compatible
with the Bernstein filtration) -- together with sharp minimum generator bounds and a
positive-characteristic modular versus non-modular dichotomy:

1. **Simplicity, projectivity, and universal `K_0` rank-two obstruction**
   (`weyl_invariant_projective_and_simple`, `weyl_grothendieck_rank_two_obstruction`,
   `weyl_free_over_invariants_iff`, `mathoverflow_459677`, `symmetric_weyl_not_free`): for every
   field `k` of characteristic zero and every finite `G <= Aut_k(A_n(k))`, the fixed ring
   `R = A_n(k)^G` is a simple domain and `A_n(k)` is finitely generated projective over `R`. When
   `n >= 1` and `G` is nontrivial, outer-action Morita reduction to a prime-order cyclic subgroup
   `C_p`, Zariski descent to a finite field `F_q` of prime characteristic `ell != p`, orbit
   counting on `F_q`-rational characters of the Revoy center (`p` does not divide `ell^{2 n f}`),
   Azumaya specialization to `M_{ell^n}(bar F_q)`, and Skolem-Noether spectral projections prove
   that `A_n(k)^r (+) R^s` is never isomorphic to `R^t` for `r >= 1`, and that
   `A_n(k)^{r_1} (+) R^{s_1} ~= A_n(k)^{r_2} (+) R^{s_2}` implies `(r_1, s_1) = (r_2, s_2)`. Thus
   `A_n(k)` is left (or right) free over `A_n(k)^G` if and only if `G` is trivial; in particular,
   for `G = S_n` (`n >= 2`), `A_n(k)` is neither free, nor stably free, nor rationally free over
   `A_n(k)^{S_n}`.
2. **Sharp minimum number of generators** (`weyl_min_generators_ge_card_succ`,
   `weyl_min_generators_three_sharp`): combining projective splitting over `A_n(k) * G` with left
   Ore rank monotonicity over `A_n(k)` shows that every finite left `A_n(k)^G`-generating set of
   `A_n(k)` has size at least `|G| + 1` whenever `n >= 1` and `G` is nontrivial. This bound is
   attained at `|G| + 1 = 3` both for the sign involution `{+-1}` on `A_n(k)` (`n >= 1`) and for
   `S_2` on `A_2(k)`.
3. **Positive-characteristic dichotomy** (`weyl_char_p_artin_schreier_free`,
   `weyl_char_p_nonmodular_not_free`): over every field `k` of prime characteristic `p > 0` and for
   every `n >= 1`, under the modular Artin-Schreier translation subgroup `G ~= (Z/pZ)^n` of order
   `p^n`, `A_n(k)` is a free left `A_n(k)^G`-module of exact rank `p^n` and `A_n(k)^G ~= A_n(k)` as
   `k`-algebras; by contrast, non-freeness and the `K_0` obstruction persist for `{+-1}` (`p != 2`,
   `n >= 1`, with exact generator count `3`) and for `S_n` (`n >= 2`, `p` not dividing `n!`, with
   generator count at least `n! + 1`).

## Repository Layout

- `Mathoverflow459677.lean` -- standalone universe-polymorphic formalization (8,945 lines, 18
  selective Mathlib imports, 9 public definitions, 9 exported theorems, and 217 private
  declarations in namespace `Mathoverflow459677`).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- self-contained theorem-statement
  specification, solution re-export, and `comparator` configuration for all 9 exported theorems.
- `paper/mathoverflow_459677.tex`, `paper/mathoverflow_459677.pdf` -- companion 24-page AMS paper
  with line-indexed tables covering all public definitions, exported theorems, and principal
  internal lemmas.
- `formalization.yaml` -- `v0.4` formalization metadata and statement alignment table.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `docbuild/` -- Lake package and
  `doc-gen4` configuration pinned to `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2`.
- `scripts/`, `test/`, `.github/workflows/ci.yml` -- source hygiene checks, `formalization.yaml`
  validator and test suite, and continuous integration workflow.

## Exported Declarations

All public declarations live in namespace `Mathoverflow459677`:

| Declaration | Kind | Line | Description |
| :--- | :--- | :--- | :--- |
| `WeylRel` | `inductive` | `#L70` | Canonical Weyl commutation relations on `FreeAlgebra k (Fin n (+) Fin n)` |
| `WeylAlgebra` | `abbrev` | `#L84` | The `n`-th Weyl algebra `A_n(k) = RingQuot (WeylRel k n)` |
| `weylX` | `def` | `#L88` | Coordinate generator `x_i` of `A_n(k)` |
| `weylD` | `def` | `#L92` | Differential generator `d_i` of `A_n(k)` |
| `invariantSubalgebra` | `def` | `#L97` | Pointwise fixed subalgebra `A_n(k)^G` for `G <= Aut_k(A_n(k))` |
| `symmetricSubgroup` | `def` | `#L112` | Coordinate-permutation subgroup `S_n <= Aut_k(A_n(k))` |
| `signSubgroup` | `def` | `#L130` | Simultaneous sign-involution subgroup `{+-1} <= Aut_k(A_n(k))` |
| `artinSchreierSubgroup` | `def` | `#L166` | Characteristic-`p` Artin-Schreier translation subgroup `(Z/pZ)^n` |
| `IsGeneratedByAtMost` | `def` | `#L209` | Finite left-module generation by at most `m` elements |
| `weyl_invariant_projective_and_simple` | `theorem` | `#L8205` | `A_n(k)^G` is a simple domain and `A_n(k)` is finite projective |
| `weyl_grothendieck_rank_two_obstruction` | `theorem` | `#L8336` | `A_n(k)^r (+) R^s !~= R^t` (`r >= 1`) and rank-2 `K_0` independence |
| `weyl_free_over_invariants_iff` | `theorem` | `#L8456` | Left and right freeness of `A_n(k)` over `A_n(k)^G` iff `Subsingleton G` |
| `mathoverflow_459677` | `theorem` | `#L8566` | Universal negative resolution of MathOverflow question 459677 |
| `symmetric_weyl_not_free` | `theorem` | `#L8582` | Non-freeness and non-stable-freeness over `A_n(k)^{S_n}` for `n >= 2` |
| `weyl_min_generators_ge_card_succ` | `theorem` | `#L8617` | Universal lower bound `mu_{A_n(k)^G}(A_n(k)) >= |G| + 1` |
| `weyl_min_generators_three_sharp` | `theorem` | `#L8637` | Sharp minimum generator count `3` for `{+-1}` (`n >= 1`) and `S_2` (`n = 2`) |
| `weyl_char_p_artin_schreier_free` | `theorem` | `#L8741` | Prime-char Artin-Schreier freeness of rank `p^n` and `A_n(k)^G ~= A_n(k)` |
| `weyl_char_p_nonmodular_not_free` | `theorem` | `#L8764` | Non-modular prime-char persistence for `{+-1}` (`p != 2`) and `S_n` (`p \nmid n!`) |

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py Mathoverflow459677.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

Every exported theorem is proved without `sorry`, `decide`, `native_decide`, heartbeat overrides,
or custom axioms, and depends only on `[propext, Classical.choice, Quot.sound]`.

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the Apache
License, Version 2.0 (`LICENSE`).
