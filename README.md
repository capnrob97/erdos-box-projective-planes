# Thin blocks without boxes, on projective-plane sizes, with Lean proofs

Take a block of cells: `a` layers, each one a table with `b` rows and `c` columns. Fill as many cells as you
can, but never all 8 corners of a box. (A box is any two layers, two rows and two columns. They need not be
next to each other.) How many cells can you fill? Call the answer `F(a,b,c)`.

This repository answers the question for two endless families of thin blocks. The sizes come from
projective planes, which are very regular patterns of points and lines.

- **[Thin_blocks_proof.pdf](Thin_blocks_proof.pdf)**: the proofs in ordinary mathematics. Start here.
- **[Thin_blocks_Lean_proof.pdf](Thin_blocks_Lean_proof.pdf)**: the same text with the Lean lemma and line numbers for each step, and all the Lean files.
- **The paper**, "Three disjoint projective planes and the box problem on thin blocks", is published as [hexagon:2612.12977](https://hexagonmath.org/2612.12977).
- **The Lean proofs on prove2.me**: [PROVE2ME.md](PROVE2ME.md) has a link for each of the 43 theorems.

**New in version 1.0.3:** the links to the paper and to prove2.me. The PDFs, the Lean files and the examples are the same as in
version 1.0.2.

**New in version 1.0.2:** one sentence about earlier work in the two PDFs is corrected. It said that the set `2D` is an oval
of the plane, which is false when `q` is a power of 2. A reference is added. No proof used that sentence, and no Lean file changed.

**New in version 1.0.1:** the file `PlaneBox/SingerB2.lean` is gone. It was an unfinished draft that got into version 1.0 by
mistake. It has errors, and no other file used it, so Lean never built it. The results and all other Lean files are the same.

## Results

Everything here is proved in Lean 4, a program that checks each step of a proof. In all results, `q` is a prime
power (2, 3, 4, 5, 7, 8, 9, 11, 13, 16, ...), and `C(a,2) = a(a-1)/2` is the number of pairs of layers.

**1. Three layers, square tables (the main result).** For every prime power `q ≥ 3`, with `n = q² + q + 1`:

> `F(3, n, n) = n² + 3n(q+1)`

| q | n | Most cells in 3 × n × n |
|---|---|---|
| 3 | 13 | 325 |
| 4 | 21 | 756 |
| 5 | 31 | 1519 |
| 7 | 57 | 4617 |
| 8 | 73 | 7300 |

For `q = 2` the formula is false.

**2. Any number of layers, almost square tables.** For every number of layers `a ≥ 1`:

> `F(a, q²+q+1, q²+q) = (q²+q+1)(q²+q) + C(a,2)·(q²+q)(q+1)` exactly when `C(a,2) ≤ q`

So for a fixed number of layers the formula is right for all prime powers from some point on.

**3. Any number of layers, square tables.** If `C(a,2) ≤ q` and `n = q² + q + 1`, then `F(a,n,n)` is at most
`n² + C(a,2)·n(q+1)`, and at most `C(a,2)·(q+1)` below that number. The upper number is the exact answer for four layers with
`n = 57, 73, 91, 133, 183`, and for five layers with `n = 183`.

`Check.lean` states all the results, and the main steps, in plain form.

## What is new, and what is known

- The upper limit is due to E. Mulrenin and B. Nagle, *Some imbalanced hypergraph Zarankiewicz numbers*, Bulletin of the ICA 102 (2024), 116–128.
- The rule for when the limit is reached is in our earlier paper [hexagon:2612.10782](https://hexagonmath.org/2612.10782). That paper also has a formula like result 2 for the slightly smaller tables with `q²` rows and `q²+q` columns. **Result 2 is a small step from there.**
- The disjoint tables for result 2 extend a construction of K. Berg, published by S. Fenner, W. Gasarch, C. Glover and S. Purewal, *Rectangle free coloring of grids* ([arXiv:1005.3750](https://arxiv.org/abs/1005.3750)).
- The limits for one flat table are due to Kővári, Sós and Turán (1954) and Reiman (1958). The number sets used for result 1 are Singer's (1938).
- Result 1 means that three projective planes of order `q` can be placed in one table without sharing a place. For some single sizes this was known: Ćustić, Krčadinac and Zhou, [*Tiling groups with difference sets*](https://doi.org/10.37236/5157) (2015), for `q = 5, 7, 8`, and Krčadinac, [*Small examples of mosaics of combinatorial designs*](https://arxiv.org/abs/2405.12672) (2024), for `q = 3`. With the rule above, their examples also give our numbers for these sizes. For every prime power `q ≥ 3` together we have not found it.
- We have not found result 1, or results 2 and 3 in this form, in the literature (last search: 30 December 2026). If you know an earlier source, please open an issue.

## How it was checked

- The definitions in `PlaneBox/Defs.lean` and the statements in `Check.lean` were written before the proofs and did not change. If a theorem said anything weaker or different, `Check.lean` would not compile.
- The Lean proofs use only Lean's three standard axioms. The finite checks are run by Lean itself (`decide`), not by an outside program.
- `check_examples.py` does not use Lean. It builds the 12 example blocks in `examples.json`, and the blocks of result 2 for some small `q`, and checks them cell by cell.

## What could still be wrong

- Lean checks the proofs, not the meaning of the definitions. Please read `PlaneBox/Defs.lean`; it is short.
- Someone may have proved some of this before. We searched, but we can miss things.
- No mathematician has reviewed this work.

## Check it yourself

You need [elan](https://github.com/leanprover/elan) and a computer with 32 GB of memory. One file (`Seven.lean`) needs
about 12 GB. The build takes a few minutes on a fast machine.

```bash
sha256sum -c SHA256SUMS
lake exe cache get
lake build
lake env lean Check.lean
python3 check_examples.py
```

`Check.lean` must print `[propext, Classical.choice, Quot.sound]` for each of its 43 theorems.
Lean version 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

## Who did what

- **Robert Foster** directed the project and is responsible for this release.
- **Claude** (Anthropic) chose the question, found the proofs, wrote the definitions, the statements and the plans, joined the parts, checked every proof, and wrote the documents.
- **Clyde**, a local agent (OpenClaw running Qwen4-35B-A3B on a DGX Spark), proved the main theorems in Lean: the upper limit, the Singer sets, the step from one set to three disjoint sets, and the final theorems. Clyde had the statements, the ideas and hints, not finished proofs.
- **Bonnie**, a local agent (Hermes Agent with qwen3.6 27B), found the tables for `q = 3`, `4` and the six tables for `q = 7`, and proved many of the counting lemmas in Lean.
- **Floyd**, a local agent (Hermes Agent with qwen3.8 27B), proved the lemmas about zeros of polynomials, several about tables, and the examples for four layers with `n = 91, 133, 183`.
- **Bugsy**, a local agent (Hermes Agent with Qwen4-35B-A3B on a Tiiny AI Pocket Lab), proved lemmas for any number of layers, much of the construction from points and lines, and the ten sets for five layers.

Many Lean files say who wrote them.

## License

MIT, see `LICENSE`.
