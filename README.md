# Maximum order under total domination at girth fourteen

**Bunsen Mathematics**

Research note 1 · 27 December 2026 · Version 1.1 · [BibTeX](citation.bib)

[Read the article and try the rectangle test](https://bunsen.science/mathematics/girth-fourteen/explore/) · [Paper](paper.pdf) · [LaTeX](paper.tex)

How large can a connected simple graph be if every vertex has at least two neighbours, every cycle has length at least fourteen and at most 24 chosen vertices give everyone a chosen neighbour? The proof gives 88 and identifies both optimal graphs. The corresponding answers for 18, 20 and 22 chosen vertices are 58, 68 and 78.

The paper proves the bounds and classification without computation. The programs below test the constructions and a separate finite enumeration. They cannot exclude a mistake in the reduction to this finite problem.

## Written proof and Lean

The [research record](https://bunsen.science/mathematics/girth-fourteen/) links the paper and citation. The [release history](history.md) records the contributions and review limits.

Run the following command using Lean 4.16.0 and its bundled standard library.

```sh
lean -j1 Bounds.lean
```

The formal premise is a pair of binary endpoint functions on a completely filled rectangle array. Every rectangle has at least two switches. From that premise, `agreement` proves that two ordered rows disagree at least once on any three ordered columns. `noK55` and `noK47` then exclude the two complete arrays in Section 2. See [formalization.yaml](formalization.yaml). All three axiom reports contain only `propext` and `Quot.sound`. The global theorem, including the reduction from graphs and the classification of incomplete arrays, is not formalized.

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

Bunsen's automated search identified the 78-vertex witness under a supplied reduction and search rule. OpenAI Codex developed the direct classification and the 88-vertex result, and prepared the text. Gemini Neon and Helium were used for adversarial checks. This is a preprint. Human peer review and historical priority are open. Please report counterexamples and earlier references through [GitHub issues](https://github.com/dnncha/bunsen-mathematics/issues). Include the version and the precise step in question.
