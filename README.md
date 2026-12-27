# Maximum order under total domination at girth fourteen

**Bunsen Mathematics**

Research note 1 · 27 December 2026 · Version 1.2 · [BibTeX](citation.bib)

[Read the article and try the rectangle test](https://bunsen.science/mathematics/girth-fourteen/explore/) · [Paper](paper.pdf) · [LaTeX](paper.tex)

How large can a connected simple graph be if every vertex has at least two neighbours, every cycle has length at least fourteen and at most 24 chosen vertices give everyone a chosen neighbour? The proof gives 88 and identifies both optimal graphs. The corresponding answers for 18, 20 and 22 chosen vertices are 58, 68 and 78.

The paper proves the bounds and classification without computation. The programs below test the constructions and a separate finite enumeration. The Lean proof uses finite calculations checked by the kernel for parts of the classification.

## Written proof and Lean

The [research record](https://bunsen.science/mathematics/girth-fourteen/) links the paper and citation. The [release history](history.md) records the contributions and review limits.

**Lean proves Theorem 1, including the isomorphism classification.** The combined statement is [theorem1 in Conclusion.lean](Conclusion.lean). It gives the quadratic ceiling and equality range, all four maxima and the unique qualifying set in every extremizer at those maxima. The set induces a perfect matching. [Structure.lean](Structure.lean) also identifies the set by degree. [Corollary.lean](Corollary.lean) proves the four matching maxima and the correspondence of isomorphism classes.

| Budget | Maximum order | Lean theorem | Representatives |
| --- | --- | --- | --- |
| 18 | 58 | `classes18` | `g58` |
| 20 | 68 | `classes20` | `g68A`, `g68B` |
| 22 | 78 | `classes22` | `g78` |
| 24 | 88 | `classes24` | `g88same`, `g88different` |

For example, `classes24` starts with **any** eligible graph on 88 vertices and proves it is isomorphic to one of the two explicit graphs. [Examples.lean](Examples.lean) checks that both qualify and `distinct88` rules out an isomorphism between them. The notion of isomorphism in [Rigidity.lean](Rigidity.lean) requires a permutation of all vertices carrying every adjacency list to the corresponding list up to permutation.

Start with [Theorem.lean](Theorem.lean) for the numerical results and `Packing.sharp` for the universal equality conditions. `Maximum r n` asserts existence at order n and an upper bound on **every** eligible graph for that budget. `Eligible` uses an adjacency list on the initial segment of the natural numbers. `Girth` quantifies over all simple closed walks of length at least three. `Dominates` requires a selected neighbour for every vertex, including each selected one.

With Lean 4.16.0 and its bundled standard library, run the following command at the repository root.

```sh
sh replay.sh
```

The script checks three independent groups of modules in parallel, then their dependents, in a temporary build directory and compares the reported dependencies with [axioms.txt](axioms.txt). The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The finite checks use Lean kernel reduction.

* [Stars.lean](Stars.lean) extracts a star cover from any given total dominating set. [Census.lean](Census.lean) counts its pairs and larger stars. The argument works with the original budget inequality throughout.
* [Walk.lean](Walk.lean) shortens detours to simple paths. [Links.lean](Links.lean) applies girth to exclude internal links and prove uniqueness of links between trees. [Lifts.lean](Lifts.lean) derives the triangle and rectangle conditions. [Count.lean](Count.lean) covers the vertices by the chosen set and link endpoints.
* [Near.lean](Near.lean) rules out larger stars near the four maxima. In the exceptional configuration the neighbours of a pair would need a two-colouring. [Dense.lean](Dense.lean) uses a maximal independent set containing a largest neighbourhood. An edge in the complement would force too many missing cross edges. This replaces the shortest odd cycle argument.
* [Placement.lean](Placement.lean), [Shapes.lean](Shapes.lean) and [Arrays.lean](Arrays.lean) handle arbitrary hole placements. [Sharp.lean](Sharp.lean) combines the restrictions for the marked quotient and retains the shape information, including the distinction between four and six affected vertices at order 88.
* [Bounds.lean](Bounds.lean) proves agreement and excludes the two complete arrays in Section 2 under the rectangle rule.
* [Quotient.lean](Quotient.lean) counts links from the triangle restriction in Section 1. It uses a largest neighbourhood of pairs in place of a maximum independent set. The link bound includes the penalty for larger stars. At equality the proof extracts two balanced lists with all edges between them. [Strict.lean](Strict.lean) extracts five vertices from each list for budgets at least 20 and applies `noK55`. The hypotheses concern the quotient, including its size budget and endpoint rule.
* [Holes.lean](Holes.lean) excludes a five-by-six array with two disjoint holes at (0,0) and (1,1). Summing pair distances saturates the column capacities. The parity of the sum of three distances in the five common columns forces three full rows to agree in the first column, contradicting saturation.
* [Four.lean](Four.lean) excludes a six-by-six array with four disjoint diagonal holes. The five cells of each short row give at least one more repeat than the number of agreement columns that row meets. Across all four rows this gives at least 4 + 3t repeats, where t counts agreements of the full rows. Each column pair contributes at most once and the cut has size at most 3 + 3t. Both incomplete-array proofs assume the occupied rectangle rule directly.
* [Graph.lean](Graph.lean) represents the vertices by the numbers below the order. The adjacency lists must be duplicate-free, symmetric, loopless and closed on these vertices. `certified` proves connectivity by descent, checks total domination including the chosen vertices and rules out short simple cycles by following every walk without immediate reversal for up to thirteen edges.
* [Rigidity.lean](Rigidity.lean) shows that omitting any of the designated vertices would force two replacements. The first replacements are distinct across omissions and the second ones are outside that entire list. An edge between degrees four and three distinguishes the two examples at each repeated order.
* [Examples.lean](Examples.lean) gives explicit adjacency lists in the vertex order of `classification.py`. Each `_eligible` theorem checks the graph itself. Each `_unique` theorem quantifies over all total dominating sets within budget, up to permutation. The two order-88 examples are `g88same` and `g88different`, using the sixth rows E2 and E3 respectively.

See [formalization.yaml](formalization.yaml) for the statement map. The separate observation about triangle-free quotients on page 3 has a written proof. It is outside the formal claims above.

### How the classification is checked

1. [Core.lean](Core.lean) normalizes four full rows by reversing pair endpoints. [Profiles.lean](Profiles.lean) and [Balance.lean](Balance.lean) restrict each column to one of six seven-bit patterns for its base.
2. [Pattern.lean](Pattern.lean) and [ShortRows.lean](ShortRows.lean) use the rectangle rule to constrain each additional row. [Tokens.lean](Tokens.lean) checks the finite calculation that gives twelve patterns per base. [Normalize.lean](Normalize.lean) proves that the actual array occurs in the resulting list of cases.
3. [Boards.lean](Boards.lean) constructs the cases and checks the proposed permutations and endpoint reversals at every cell, including holes. [Moves.lean](Moves.lean) supplies 115 certificates for each of three bases. [Classification.lean](Classification.lean) obtains one standard array for each of budgets 18 and 22 and at most two for each of 20 and 24.
4. [Relabel.lean](Relabel.lean) compares two arrays with the same standard form. [Transport.lean](Transport.lean) and [Isomorphism.lean](Isomorphism.lean) carry the resulting relabelling back to the original graph, including both interior vertices of every path. The explicit nonisomorphic representatives then exhaust the classes.

[Deletion.lean](Deletion.lean) checks all six deletions on the explicit adjacency lists. Removing one pair and the eight interior vertices on its incident paths takes either graph at 88 to the graph at 78. The two deletions there give the graphs at 68. Each of these has a deletion giving the graph at 58.

### Distinguished matchings

[Matched.lean](Matched.lean) names a vertex by its matching pair and a Boolean endpoint. The matching edges are implicit. Each ordered pair of distinct names has a list of the endpoint combinations joined by other edges. Simplicity excludes duplicate combinations. The model initially allows several different edges between two pairs. The degree condition gives each endpoint at least one further neighbour, and connectivity says that a colouring constant along links is constant on all pairs.

A cycle is written starting just after a nonmatching edge. A visit records the pair entered, the endpoint reached and the endpoint used to leave. Changing endpoints traverses the matching edge. Disjoint visits enforce simplicity, including when a cycle visits the same pair twice at different endpoints. A visit costs one edge plus one for a change. The girth condition excludes costs three through five. Three visits costing six are precisely an alternating six-cycle.

[Cycles.lean](Cycles.lean) derives the quotient conditions. [MatchingBound.lean](MatchingBound.lean) uses them to bound the number of edges. [Suppression.lean](Suppression.lean) and [Compression.lean](Compression.lean) verify compression in the reverse direction. [Signed.lean](Signed.lean) describes matching-preserving isomorphisms by permutations of the pairs and independent reversals of endpoints. [Bijection.lean](Bijection.lean) states and proves the correspondence from representatives. The proof of [corollary2](Corollary.lean) gives maxima of 29, 34, 39 and 44 edges and both directions of the correspondence at equality. It uses the common classification instead of following the paper’s expansion argument for the upper bound.

The external catalogue comparison and historical priority are outside the Lean statements.

## Check the examples and the classification

Use Python 3.11 in this directory.

```sh
uv run --no-project --python 3.11 --with-requirements requirements.txt python verify.py
```

With a fresh virtual environment you can instead install the pinned packages with pip and run `python verify.py`. No network access is needed after installation for the main checks.

* `classification.py` expands every construction, checks its graph properties and tests the endpoint labels on all bipartite shapes at the stated equality counts. Shapes are enumerated up to isomorphism by successive deletions, retaining minimum degree two.
* `uniqueness.py` fixes the first mark at each pair to zero, encodes the four corner changes with exclusive-or constraints and requires at least two changes in every rectangle. It compares all satisfying mark assignments with all relabellings of the proposed graphs. The input in `projection.json` retains just the budget and marked edges of the original 78-vertex example. The entries are zero-based, with consecutive vertices 0 and 1, 2 and 3, and so on forming the pairs.
* In `priority/classification.json` a key gives the dimensions and hole count. Each array lists numbers of normalized assignments per shape, sorted by size. Of ten eligible six-by-six shapes, eight have none. The others have 48 and 144 respectively, each a single isomorphism class.

## Optional comparison with the Afzaly and McKay catalogue

Download the four original files from [the catalogue](https://users.cecs.anu.edu.au/~bdm/data/extremal.html) and run the complete verification. The reference record in `priority/catalogue.json` includes the file digests. The files are not redistributed here.

```sh
mkdir -p data
for tag in 18e29 20e34 22e39 24e45
do
  name="c345_n${tag}.s6"
  curl -fsSL "https://users.cecs.anu.edu.au/~bdm/data/extremal/$name" -o "data/$name"
done
uv run --no-project --python 3.11 --with-requirements requirements.txt python verify.py data
```

The check compares perfect matchings and tests for alternating six-cycles by looking for triangles after contraction. At 24 vertices the example labelled “different” extends to the 45-edge catalogue graph by adding edge (9, 11). The example labelled “same” admits no such extension. The saved mappings take construction vertices to catalogue vertices.

## Contributions and review

Donncha O’Toole founded and directed the Bunsen research programme and commissioned separate AI reviews of the proof.

We thank Qirui Zhu for pointing us to the cycle lift in [Kang and Pirot, Proposition 9](https://arxiv.org/pdf/1511.08826v2#page=11) and for observing that triangle-freeness suffices in the construction with private three-edge connectors. The two-switch condition follows from the length count on page 3. [Zhu and Wang, Section 4](https://hexagonmath.org/pdf/2611.01277v1#page=5) use a related endpoint argument under a radius equality.

Bunsen's automated search identified the 78-vertex witness under a supplied reduction and search rule. OpenAI Codex developed the direct classification and the 88-vertex result, and prepared the text. Gemini Neon and Helium were used for adversarial checks. This is a preprint. Human peer review and historical priority are open. Please report counterexamples and earlier references through [GitHub issues](https://github.com/dnncha/bunsen-mathematics/issues). Include the version and the precise step in question.
