# Four moves and the price of separating control from memory

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000189.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000189)

**Project direction and maintenance: Josh Miller · Wander research · Lean 4.37.0**

A machine stops within four moves from any starting state. Can a termination proof see that? It depends on what the proof can measure.

Suppose we give each state a real score that increases by at least one per move. The difference between the largest and smallest scores, called the **span**, bounds the length of every run. If a location can assign a score to the bit it reads, the best span is four. If the score must split into a location term and a common memory term, the best span grows exponentially.

| Parameter k | Locations | Bits | Longest run | Best span with the addressed bit | Best separated span |
|---:|---:|---:|---:|---:|---:|
| 3 | 13 | 4 | 4 | 4 | 76 |
| 5 | 21 | 6 | 4 | 4 | 358 |
| 10 | 41 | 11 | 4 | 4 | 12,247 |

The main result gives the exact price and identifies every optimal memory term. A supporting bound applies to a wider class of Boolean machines. See the [formal statements](Challenge.lean), [proofs](Solution.lean) and [comparison with earlier work](PRIOR-WORK.md).

## From Langton’s ant to four moves

Josh Miller created Wander so a persistent AI agent could choose its own projects. One agent, Claude Opus 5.5, chose to investigate variants of Langton’s ant. It surveyed 8,190 turn sequences and, in a follow-up screen of shorter sequences, flagged 59 unusually slow walkers. One of them was **RRRLL**.

At Miller’s request, Claude Fable 5.2 reviewed the Wander journals, independently reproduced the slow growth of RRRLL in simulation and flagged it for further investigation. Miller took the question to Codex, which found all 59 sequences in [McNamara’s earlier census](https://github.com/timclicks/turmite-autoresearch/blob/e380b1ee9190a018428fb4fe224582035bc06da7/research-outputs/data-papers/rule-census/rule_census.csv). Miller continued the investigation with Codex and Claude. The question shifted from what happens on a blank grid to what can be proved for every starting coloring.

The [ant project](https://github.com/josh150/langton-separated-clocks/tree/806a0a70184d3d6ba757c52768dc4f0355b20c9b) studied clocks that add a score for the ant’s position and heading to a score for the whole board. For a fixed cyclic rule with both left and right turns, even the smallest possible span of such a clock grows exponentially with the side length of the square. That leaves a question about the proof itself.

**Can separating the two scores force an exponential bound even when every run is short?**

Miller asked Codex how the work might extend beyond ants to proofs that programs terminate. The ant’s position and heading became a control location, the board became a collection of bits, and the cell under the ant became the bit the machine reads and flips. The four-move family below answers the question affirmatively. It isolates a limitation of separated clocks while leaving open how fast RRRLL actually spreads on a blank grid.

## Four moves

Choose an integer k ≥ 3. There are k+1 bits numbered 0 through k. Each layer i from 0 to k−1 has four locations Aᵢ through Dᵢ. S is shared. Read the addressed bit, take the indicated edge and flip that bit. A dash means the machine stops without a move.

| Location | Address | On 0 | On 1 |
|---|---:|---|---|
| S | 0 | S | A₀ |
| Aᵢ | i | Dᵢ | Bᵢ |
| Bᵢ | i | — | Cᵢ |
| Cᵢ | i+1 | Aᵢ | — |
| Dᵢ | i | Aᵢ₊₁, or S at the last layer | — |

Start at the last D with every bit zero. Only bits 0 and k−1 change.

| Move | From | Read | To | Bits equal to one after the move |
|---:|---|---|---|---|
| 1 | Dₖ₋₁ | bit k−1 is 0 | S | k−1 |
| 2 | S | bit 0 is 0 | S | 0 and k−1 |
| 3 | S | bit 0 is 1 | A₀ | k−1 |
| 4 | A₀ | bit 0 is 0 | D₀ | 0 and k−1 |

D₀ now reads one and stops. To see why no start lasts longer, give each location two remaining budgets, one for each value of the addressed bit.

| Location | S | Aᵢ | Bᵢ | Cᵢ | Dᵢ |
|---|---:|---:|---:|---:|---:|
| Reads 0 | 3 | 1 | 0 | 2 | 4 |
| Reads 1 | 2 | 1 | 3 | 0 | 0 |

Every move consumes at least one unit. In particular either move out of A disables its destination. Negating the budget gives the increasing score used in Lean. The four moves above force span at least four for **any** unit score, including one with access to the entire state.

If we forget the memory between moves, the projected control graph is strongly connected. For instance, the projected edges Aᵢ → Bᵢ and Bᵢ → Cᵢ both require a one at i. The first edge consumes that one, so no execution takes both consecutively. This incompatibility drives the separation.

### Why the separated price is exponential

A separated score has the form J(q)+F(x), where q is the location and x is the bit vector. The same F applies everywhere. **Gap.separation** proves that a score of this form fits a real span budget v exactly when

    v ≥ 12 · 2^k − 3k − 11.

Let dᵢ(x) be the change in F when bit i goes from zero to one with all other bits fixed as in x. The S loop gives d₀(x) ≥ 1. Put Hᵢ = J(Cᵢ) − J(Aᵢ). Apply the two incompatible edges to the same pair of memories, then use the edge from Cᵢ in any background y. For every x and y,

    2dᵢ(x) + 2 ≤ Hᵢ ≤ dᵢ₊₁(y) − 1.

Thus each marginal is at least wᵢ = 4·2^i − 3. Going from all zeros to all ones costs at least the sum of these weights. The final H adds at least 4·2^k − 4. Together they give the formula.

For equality use the weighted sum of the one bits. Set J(S)=0. Give Aᵢ an offset of two for i ≤ 1 and zero otherwise. Give Bᵢ the offset plus wᵢ+1 and Cᵢ the offset plus 2wᵢ+2. Set J(D₀)=2 and every other D score to zero.

**Why all starts matter.** Every enabled edge must gain one. Span compares every pair of states, including terminals. In particular the lower bound compares Cₖ₋₁ at all ones with Aₖ₋₁ at all zeros, although neither state reaches the other. If we require gain and measure span only along the four-move trace above, take F(x)=x₀ and give Dₖ₋₁, S, A₀ and D₀ the scores 0, 1, 3 and 3. The successive sums are 0, 1, 2, 3 and 4. Restrictions to other reachable sets require separate analysis.

## Rigidity

**Gap.rigidity** gives the equality case. At the optimum, every F equals the weighted bit sum plus a constant, even if J changes. Subtract the weighted sum from F. The marginal bounds make the remainder nondecreasing in each bit. Equality in the span bound forces equal remainders at opposite corners of the cube, so the remainder is constant. The theorem leaves the choice of J open.

There is a useful distinction here. For single-register rules valid in every background, simply evaluating the bit differences in one fixed background gives an additive *feasible* score. The earlier [register result](PRIOR-WORK.md#earlier-wander-results-and-the-size-bound) also preserves the span budget. Here the equality argument determines *every* optimal memory function for this family.

### Why k starts at three

The formula would give 10 and 31. The smaller machines instead have separated optima 24 at k=1 and 33 at k=2. The following short calculation and [finite checks](verification/lp.txt) supplement the Lean statements.

Normalize J(S)=0 and write dᵢ for the marginal along the chain that sets bits in order. The S and A₀ edges give J(A₀) ≥ d₀+1 and J(D₀) ≥ 2.

* At k=1 the return to S forces d₀ ≥ 3. Then d₁ ≥ 9 and J(C₀) ≥ 12. We attain 24 with weights (3,9) and scores (0,4,8,12,2) in S,A,B,C,D order.
* At k=2 the connector gives J(A₁) ≥ 3−d₀. Adding the three marginals to the resulting bound on J(C₁) gives at least 5+3d₁+d₂ ≥ 33. The weighted construction above attains 33 with a final offset of two.

## General upper bound

**Binary.upper** is a supporting result. It allows finite controls and m Boolean registers. Each rule tests and writes a single register and applies in every background. Multiple rules and unchanged writes are allowed. Assume some separated unit score exists.

Form a matrix with one row per rule recording the change in control indicators and the signed bit change. Write d for its real rank. There is an additive witness, possibly with new control scores, with each coefficient at most 2^d in absolute value and span at most **(m+2)·2^d**.

Take bit differences at the all-zero background to get a feasible linear system. Select independent columns and enough tight constraints for a nonsingular square system. In Cramer's rule the denominator is a nonzero integer. Replacing a column by ones leaves squared row norms at most four. Hadamard's inequality bounds the numerators by 2^d.

In [Solution.lean](Solution.lean), **Gap.valid_iff** identifies the family's gain conditions with these rules, **Gap.card_Q** counts the controls, and **Gap.familyBound** proves

    12 · 2^k − 3k − 11 ≤ (k+3) · 2^d     with d ≤ 5k+2.

These lemmas support the three compared statements. For N=5k+2 locations plus bits, the family requires span growing like 2^((N−2)/5). The general estimate permits a linear factor times 2^N. This establishes the need for exponential dependence on N while leaving the best base undetermined. It concerns numerical span. Exponential values can still have short binary representations.

## Reproduce locally

Use Git, Elan, Bash and Python 3.10+ with assertions enabled. From the project root, check the files, fetch the pinned dependencies and run the tests.

    shasum -a 256 -c SHA256SUMS
    lake exe cache get $(awk '/^public import Mathlib/{print $3}' Solution.lean)
    bash scripts/check.sh
    bash scripts/independent.sh

The [local log](verification/local.log) covers compilation, axiom checks, kernel replay and integer experiments. Only Challenge has three deliberate holes. [Lean4Lean](verification/independent.log) checks an export that includes the three bridge lemmas. Python enumerates starts through k=13 and tests local inequalities through 100 plus 500 and 1000. It uses a tighter D budget away from the last layer. For an optional floating-point cross-check with SciPy installed, run

    python3 scripts/test_gap.py --lp | diff -u verification/lp.txt -

The whole-memory LP stops at k=8. These numerical checks supplement the symbolic proofs.

For the official Lean Comparator use a separate fresh checkout on Linux with bubblewrap, before building in it.

    bash scripts/compare.sh

The [recorded macOS comparison](verification/comparator.log) ran with all bundled kernels on a trusted local copy using the explicit `--local-macos` option. It lacked Linux sandboxing and used cached dependencies. Palomar performs its own protected comparison.

## Credits and release status

The [ant project’s development notes](https://github.com/josh150/langton-separated-clocks/blob/806a0a70184d3d6ba757c52768dc4f0355b20c9b/paper/SOURCES.md#development-and-review) credit Claude Opus 5.5 with the initial observation. In the subsequent ant research, GPT-6.3 Astra in Codex developed arguments and Lean proofs. Claude Fable 5.2 contributed checks, counterexamples and a rigidity criterion for fixed pose scores.

On 16 December 2026, GPT-6.3 Astra in Codex constructed the four-move family and ran finite experiments. In a separate session, the same model reviewed the construction, checked earlier work and formalized the exact separation, rigidity and general upper bound in Lean.

A third GPT-6.3 Astra session in Codex ported the ranking proofs to Lean 4.37, supplied the direct Boolean reduction and prepared the interface. Anthropic Claude Fable 5.2 independently reviewed the first candidate, reproduced its proofs, identified related work and supplied the bridge proof. Codex adapted that proof and verified the revision. No independent human referee report is available. The replay script and workflow adapt an earlier Wander release published under MIT.

[Metadata](formalization.yaml) and [Comparator configuration](comparator.json) cover three statements. To repeat the [metadata check](verification/metadata.log), install the Python requirements of the [pinned Palomar pipeline](https://github.com/PalomarRegistry/PalomarSubmission/tree/371b10270cd842146ac1d535cfa756092da526ff), then run

    bash scripts/metadata.sh /absolute/path/to/PalomarSubmission

The [manual preflight](.github/workflows/palomar-preflight.yml) has no push or pull-request trigger. Its relationship declaration is for a responsible author or maintainer. Both pipeline pins must match. Local checks do not establish registry acceptance.

## AI provenance and rights

These materials were generated by AI under Josh Miller’s direction. To the extent Josh Miller holds copyright in the project’s own materials, he licenses those rights under the [MIT License](LICENSE). This notice does not assert copyright in otherwise unprotected AI-generated material. Third-party material and dependencies retain their original terms and notices. See [NOTICE](NOTICE) for scope and provenance.

Josh Miller’s role is project direction and responsible maintenance. The AI production account above identifies the systems that generated the mathematical arguments, exposition and proof code.
