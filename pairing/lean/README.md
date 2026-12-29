# What Lean checks

Run `sh replay.sh` here with Lean 4.16.0 and Python 3.11 or later. A fresh temporary directory holds all compiled modules. The replay uses the Lean standard library and the unmodified Lean sources inside [Research Note 1, version 1.2](note1.zip). It checks the SHA-256 of that [public supplement](https://bunsen.science/mathematics/girth-fourteen/verification.zip) before extracting sources. No network connection is needed once Lean and Python are installed.

The script rejects proof placeholders and native decision procedures and compares the output of the axiom queries with [the expected report](axioms.txt). Only propext, Classical.choice and Quot.sound are permitted. Kernel evaluation checks the finite certificates. To check the translation of the graph data, regenerate [Witnesses.lean](Witnesses.lean) with `python3 generate.py` and compare it byte for byte with the supplied file. The generator and the Python graph checks are outside the proof and supply no trusted results.

## Statements

All declarations below are in the GirthFourteen namespace. In the prior supplement, Graph.lean represents a graph by adjacency lists on the first n natural numbers. Eligible requires a simple connected graph, minimum degree at least two, no simple cycle shorter than fourteen and a duplicate-free set of at most r vertices containing a neighbour of every vertex, including its own members. The upper bounds allow order zero, which does not affect the positive maxima. Maximum in Theorem.lean combines an example with a bound on every eligible graph of every order.

| Claim in the [paper](../paper.tex) | Checked declarations |
| --- | --- |
| Theorem 1, odd budgets and 26 | [oddRange, maximum25, maximum26](Maxima.lean) prove the exact values. [upperBound](Upper.lean) applies to arbitrary eligible graphs. |
| Earlier even budgets 8 through 24 | [earlierMaxima and earlierPairing](Earlier.lean) give each maximum and show that every qualifying set in every extremizer has full size and induces a matching. |
| The failure at 26 | [counterexample](Maxima.lean) combines the maximum, existence, uniqueness of the qualifying set in the mixed graph, impossibility of a perfect matching on it, and the exact paired domination number 28. |
| Pairing and parity | [exception and pairedNumber28](Pairing.lean) use an explicit 28-set with partner function. [perfectEven](Parity.lean) proves even cardinality for any finite duplicate-free set with a fixed-point-free involution along edges. Paired requires exactly one neighbour in the set. PerfectOn allows additional edges. |
| Equality in the order bound | [saturation](Saturation.lean) proves that each qualifying set uses its entire budget, has a star cover with no edges across stars, and every outside vertex has one neighbour inside and one outside. |
| Theorem 2, individual examples | [Witnesses](Witnesses.lean) checks eligibility for twelve graphs and uniqueness of the qualifying set up to permutation for the five examples at budgets 23, 25 and 26. [structures and exactCycle](Geometry.lean) compute the induced adjacency lists and exhibit a simple 14-cycle in the mixed graph. |
| The three examples at 26 | [distinctGraphs](Geometry.lean) separates them by the existence of edges joining vertices of specified degrees. [distinctQuotients](Geometry.lean) uses reachability by three-edge paths with both internal vertices outside the set to test bipartiteness. [pairedWitnesses](Concrete.lean) checks the two induced matchings. |
| Section 4 after normalization | [Extensions.firstPath, secondPath and extraPair](Extensions.lean) bound the possible rows for the fixed four-row array. A cell encodes the row vertex x and column endpoint y as 2x+y. The short pair row uses 4 for a hole. Each implication tests a further rectangle. The second and short rows are tested against the first path in its canonical orientation. |
| Corollary 3 | [corollary3](Matching.lean) proves attainment and the 49-edge upper bound for every qualifying system of 13 distinguished pairs. [compressionExample](Concrete.lean) compares all endpoint links of the attaining system with the three-edge paths of the paired bipartite-quotient example. |

The upper proof counts equal endpoint marks in [Agreements](Agreements.lean), bounds the thirteen-pair case using an independent set and its complement in [Thirteen](Thirteen.lean), and combines the [mixed-star cases](Mixed.lean) with the [forced-leaf obstruction](Star.lean). It need not follow the manuscript's pentagon argument. The finite searches in the formal proof do not enumerate arbitrary graphs.

## Boundaries

Theorem 2 also quantifies over **all** extremizers at 23 and 25 and **all** nonmatching extremizers at 26, up to graph isomorphism. The passage from an arbitrary equality case to the normalized array and the relabelling back to an unmarked graph remain written arguments. Uniqueness of a vertex set in each explicit graph is a different assertion. Sections 7 and 8 use separate computer enumerations. No claim about their counts is part of this Lean development.

In Matched.lean each vertex is a pair identifier and a Boolean endpoint. The matching edge within each pair is implicit. The symmetric link lists give the remaining edges. A visit costs one for the outgoing link and one more when it crosses the pair. The cycle rule excludes lengths below six and length six with three matching edges. The proof uses this representation directly. It does not formalize a general equivalence with a separate adjacency-list representation of a graph with a specified perfect matching.

See the [review record](../README.md#review-and-provenance) for what the independent readers examined and what changed afterward.
