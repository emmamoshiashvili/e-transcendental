# e is transcendental — a Lean 4 proof

A formal proof in [Lean 4](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4) that Euler's number `e` is transcendental (Hermite, 1873):

```lean
theorem Real.transcendental_exp_one : Transcendental ℤ (Real.exp 1)
```

`#print axioms` reports only Lean's standard axioms: `propext`, `Classical.choice` and `Quot.sound`.

This is item 67 on the ["100 theorems" list](https://leanprover-community.github.io/100.html), which as of November 2026 is not yet in Mathlib.

## How the proof works

The hard analytic estimate is already in Mathlib as [`LindemannWeierstrass.exp_polynomial_approx`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/NumberTheory/Transcendental/Lindemann/AnalyticalPart.lean) (Yuyang Zhao). It says: for an integer polynomial `f` with `f(0) ≠ 0` and every large prime `p`, there are an integer `n` not divisible by `p` and an integer polynomial `g` such that `n·eʳ − p·g(r)` is at most `cᵖ/(p−1)!` at every root `r` of `f`.

This repository adds Hermite's arithmetic argument on top (about 150 lines):

1. **Core lemma** (`LindemannWeierstrass.intCast_add_sum_mul_exp_ne_zero`). If `S` is a finite set of nonzero integers and `a ≠ 0`, then `a + ∑_{t∈S} bₜ eᵗ ≠ 0` for any integers `bₜ`.
   Apply the estimate to `f = ∏_{t∈S} (X − t)`. The integer `M = n·a + p·∑ bₜ g(t)` is a sum of approximation errors, so `|M| < 1` for a large prime `p`. But `p` divides neither `n` nor `a`, so `p ∤ M` and `M ≠ 0`. That is a contradiction.
2. **Main theorem** (`Real.transcendental_exp_one`). If `q(e) = 0` for a nonzero integer polynomial `q`, divide by the lowest power `eʲ` with a nonzero coefficient. This gives `aⱼ + ∑_{k≠j} aₖ e^(k−j) = 0`, which the core lemma rules out.

A full write-up, including a proof of the analytic lemma, is in [`paper/e_transcendental.tex`](paper/e_transcendental.tex).

## Checking the proof

You need [elan](https://github.com/leanprover/elan) (the Lean version manager). Then:

```bash
git clone https://github.com/BeautifulPrinessxx/e-transcendental
cd e-transcendental
lake exe cache get   # downloads prebuilt Mathlib (several GB)
lake build
```

The project pins Mathlib commit `8ec7bd8` (27 November 2026) and Lean `v4.37.0-rc1`.

## Status and related work

- [mathlib4#28013](https://github.com/leanprover-community/mathlib4/pull/28013) by Yuyang Zhao proves the full Lindemann–Weierstrass theorem, from which this result follows. This repository is a short, direct proof that uses the already-merged analytic part of that work.
- This code was written with the help of an AI assistant (Claude) and checked by the Lean kernel.

## License

Apache 2.0, the same as Mathlib. See [LICENSE](LICENSE).
