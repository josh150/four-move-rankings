# What the four-move example adds

The comparison concerns the **smallest global span** of a real score with unit gain on every enabled edge. The machine is deterministic and partial, and every state is a possible start. The particular combination worth comparing is a longest run of four, a strongly connected projected controller, an exact exponential separated optimum, uniqueness of the optimal memory function up to translation, and span four when each location can inspect its addressed bit. Our search found no earlier statement covering this combination. Priority remains open.

## Control offsets and common weights

[Brázdil et al. (2017), §3](https://arxiv.org/pdf/1708.09253) and [Brázdil et al. (LICS 2018), §4, Theorem 4.1 and Figure 3](https://arxiv.org/pdf/1804.10985#page=6) use common counter weights and location offsets in vector addition systems with states (VASS). Here is the precise connection for the flip machine.

* Represent each bit by two places with one token between them. A flip moves that token to the other place.
* On these markings the two weights contribute a constant plus their difference times the bit. Conversely, add a common offset to the two weights to make both nonnegative without changing any flip gain. Negate our score for the decreasing convention.
* Thus the additive ranking inequalities coincide under this encoding. The asymptotic VASS analysis permits larger initial counters. Two tokens in one place can enable the two consumptions that one Boolean bit forbids. The objective here is the exact span over the fixed Boolean product.

[Wimmel and Wolf (2012)](https://arxiv.org/pdf/1208.2159) study how a Petri-net state equation can lose execution order. A related loss occurs here when we add inequalities that hold in separate contexts. The projected excursion through A, B and C need not even satisfy the state equation from a one-token marking. The proof only requires that each individual edge be enabled somewhere.

## What a location can see

[Alias, Darte, Feautrier and Gonnord (SAS 2010)](https://perso.ens-lyon.fr/christophe.alias/pub/sas2010.pdf) allow different affine functions at different control points. A two-entry table at q is a special case. It has constant term K(q,0) and coefficient K(q,1)−K(q,0) on the addressed bit.

In the feature language of [Pommerening, Helmert and Bonet (AAAI 2017)](https://ai.dmi.unibas.ch/papers/pommerening-et-al-aaai2017.pdf), count the location as one variable. The additive score uses features of dimension one. The local table uses features of dimension at most two. An arbitrary F may use interactions of higher dimension. For this machine, restricting to additive F preserves the optimal span. The comparison concerns potentials required to improve on **every** enabled move, whereas a descending planning heuristic can work by offering **some** improving successor.

[Seipp et al. (IJCAI 2016), Theorem 9](https://ai.dmi.unibas.ch/papers/seipp-et-al-ijcai2016.pdf#page=6) construct a dimension-two VisitAll heuristic using exponentially growing weights. Exhibiting such weights leaves open whether an optimum must pay an exponential price. [Dold and Helmert (ICAPS 2024)](https://ai.dmi.unibas.ch/papers/dold-helmert-icaps2024.pdf) give criteria for lower bounds on feature dimension. Here both classes have feasible scores. We measure the cost of the restriction through their minimum spans.

## Earlier Wander results and the size bound

The [earlier ant formalization](https://github.com/josh150/langton-separated-clocks/blob/806a0a70184d3d6ba757c52768dc4f0355b20c9b/Challenge.lean) proves a register replacement theorem for fixed control scores and a criterion for additivity of all minimizing fields with a common alphabet. Existence of a budget-preserving additive replacement here specializes that result. The new equality statement fixes the actual bit weights across *all* optimal choices of control scores for this family. The proof uses the marginal inequalities directly.

[Dold and Helmert (HSDIP 2026), Theorem 10](https://ai.dmi.unibas.ch/papers/dold-helmert-icaps2026wshsdip.pdf#page=3) obtain integer representatives preserving heuristic comparisons with weights bounded by n^(n/2) for n nonzero weights. They also use Cramer's rule and Hadamard's inequality. Our supporting argument exploits a different restriction. Each gain row has at most three nonzero entries, all ±1. After column selection and replacement by ones, the Euclidean row norms are at most two. This gives a 2^d bound on real coefficients at rank d, with freedom to change how unrelated states are ordered. We claim no new general determinant method or synthesis algorithm.
