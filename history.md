# Version history

## Research note 1 · Version 1.2 · 27 December 2026

Page 3 cites the cycle lift in Kang and Pirot, Proposition 9, and counts the pair edges used by a lifted four-cycle. Page 9 distinguishes the radius equality in Zhu and Wang. The figure, matching and source links now open the indicated pages. Qirui Zhu pointed out the earlier reference and the triangle-free variant proved separately on page 3. Theorem 1 and Corollary 2 are unchanged. This supplement includes the Lean proofs of both results developed since v1.1.

## Research note 1 · Version 1.1 · 27 December 2026

Bunsen Mathematics is the institutional author. Donncha O’Toole founded and directed the Bunsen research programme and commissioned separate AI reviews of the proof. This revision adds the byline, contribution credit and citation metadata and resets the paper in Latin Modern Roman. The statements, proofs and verification code are unchanged. [Version 1.1](https://github.com/dnncha/bunsen-mathematics/releases/tag/girth14-v1.1) · [Original release](https://github.com/dnncha/bunsen-mathematics/releases/tag/girth14-v1).

## Research note 1 · Version 1 · 27 December 2026

Initial public release of *Maximum order under total domination at girth fourteen*.

The Bunsen search was given the graph reduction, the search family and a rule to follow the first failed prediction. It returned 78 and its construction at budget 22. Its run at budget 24 stopped with an upper bound of 90. The later value of 88 and the human-readable proofs were developed by OpenAI Codex with additional computational experiments. The result is presented as a preprint. No assumption of novelty or human peer review is required to use the proofs.

Two Gemini Neon and two Gemini Helium sessions examined the original manuscript separately. They attacked the star reduction, the missing-edge counts, isomorphism classes and matching reformulation. A separate Neon editorial review prompted explicit treatment of the degree condition, the two distinct matching orbits at budget 20, and diagrams for the rectangle argument and both constructions. AI review of a draft does not certify the final text.

The Lean proofs cover only the agreement lemma for complete arrays and the exclusions of the complete five-by-five and four-by-seven arrays. The mapping is in formalization.yaml. The proof of the global theorem is written mathematics.

This release corresponds to the tag girth14-v1. Please include that tag and a section or page when reporting an issue.
