# The first failure of pairing at girth fourteen

Bunsen Mathematics · Research note 2 · Preprint v1.0 · 29 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [BibTeX](citation.bib) · [Interactive guide](https://bunsen.science/mathematics/pairing/explore/) · [Release](https://github.com/dnncha/bunsen-mathematics/releases/tag/pairing-v1)

[Research note 1, page 8](https://bunsen.science/mathematics/girth-fourteen/paper.pdf#page=8) asked whether every largest graph at budget 26 still has a minimum total dominating set that consists of pairs. The answer is no. The largest order is 98. One exceptional graph requires 28 vertices for paired domination. Its unique minimum total dominating set consists of ten pairs and two three-vertex paths.

## Three ways to check the results

1. Sections 1–6 give written proofs of the bounds and constructions, the unique exceptions described in Theorem 2 and the matching result. The application of the rectangle test in Section 4 includes an explicit construction.
2. The [Lean statement map](lean/README.md) specifies which universal and finite claims the kernel checks. This includes the upper bounds, the counterexample, paired domination number 28 and Corollary 3 in the distinguished-pair model. The universal classification in Theorem 2 remains a written argument.
3. Sections 7–8 use finite computations. Of 14 extremal graphs at budget 26, 13 have paired sets. Eight of their compressions have girth six, giving six underlying graphs if the perfect matching is forgotten. The counts rely on the supplied programs and libraries. Lean does not check the census.

## Replay

Unpack the [versioned supplement](https://bunsen.science/mathematics/pairing/verification.zip) into an empty directory or use the pairing directory at the release tag. Run these commands there with Python 3.11 and uv.

```sh
shasum -a 256 -c SHA256SUMS
python3 check.py > actual.txt
diff -u results.txt actual.txt
uv run --no-project --python 3.11 --with-requirements requirements.txt python crosscheck.py
uv run --no-project --python 3.11 --with-requirements requirements.txt python columns.py
(cd lean && sh replay.sh)
```

The graph checks require only the standard library. The two enumeration checks need the pinned dependencies and the final command needs Lean 4.16.0. Use pdfLaTeX twice on paper.tex to typeset the note. Run Python with assertions enabled.

* [check.py](check.py) regenerates [graphs.json](graphs.json) and checks connectivity, degree, domination and girth, using two girth calculations. It tries 46,656 path rows including both leaf orders. For the twelve constructions, vertex names start at 0 and the first `selected` vertices are chosen.
* [crosscheck.py](crosscheck.py) generates all 113 candidate quotients by adding minimum-degree vertices. It tests the 72 incidence bits by forbidding three unchanged corners at a time with CaDiCaL. For each quotient it compares the full solution set with the union of disjoint orbits of the representatives under VF2 automorphisms, restoring the first-incidence convention after permutation. It separates the 14 expanded graphs by closed walks, checks compressed graphs by girth and isomorphism, and enumerates their perfect matchings.
* [columns.py](columns.py) constructs compatible columns directly, including repeated columns and both placements of the path for unequal sides. It verifies both the normalized assignment counts and the uncoloured graphs in [small.json](small.json), then checks pairwise inequivalence with VF2. The final pairs in each output row give the number of minimum sets and the number of graphs with that many sets. At equality all vertices of degree greater than two must be selected by Section 1. At budget 15 the two row-side choices yield 10,080 and 5,076 words and together give 66 graphs.
* To repeat the original generators in a fresh copy, run `python small.py` and `python census.py /path/to/geng` in the same pinned Python environment. Build geng from [nauty 2.8.9](https://pallini.di.uniroma1.it/nauty2_8_9.tar.gz) with `./configure && make geng`. These commands rewrite their respective JSON files. They use MiniSat and XOR variables. Representative labellings may change with solver order. Run the two cross-checks again after generation.

## Reading the data

In [census.json](census.json) the keys are graph6 encodings of quotients. The 13 pairs have endpoints 2i and 2i+1 for i from 0 to 12. Each listed link joins two endpoints. For link j insert vertices 26+2j and 27+2j in that order. The field girth refers to the compression and aut to the order of the automorphism group of the expanded graph. The remaining graph is 26-mixed in graphs.json.

For small.json use vertices 0 through r−1. For even r pair consecutive vertices starting at 0. For odd r use the path 0–1–2 and pair consecutive vertices from 3 onwards. Expand each link j with new vertices r+2j and r+2j+1. The totals are in ascending order of row-side size. The entries at 20, 22 and 24 in Section 8 are from Note 1. The case at 25 is covered by Theorem 2 and its example in graphs.json.

## Review and provenance

Donncha O’Toole directed the programme. OpenAI Codex developed the mathematical argument, formalization, software and manuscript. The graph routines are adapted from Bunsen. Separate Gemini Neon and Helium sessions examined the earlier manuscript, before Sections 7–8. Another AI session compared the earlier formal statements with the paper. These reviews did not assess the new enumeration. The search for related work does not establish priority. No independent human peer review has been recorded.

[Report an issue or earlier reference](https://github.com/dnncha/bunsen-mathematics/issues). Please include the version and page or declaration.
