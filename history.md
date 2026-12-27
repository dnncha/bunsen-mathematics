# Version history

## Research note 1 · Version 1 · 27 December 2026

Initial public release of *Maximum order under total domination at girth fourteen*.

The Bunsen search was given the graph reduction, the search family and a rule to follow the first failed prediction. It returned 78 and its construction at budget 22. Its run at budget 24 stopped with an upper bound of 90. The later value of 88 and the human-readable proofs were developed by OpenAI Codex with additional computational experiments. The result is presented as a preprint. No assumption of novelty or human peer review is required to use the proofs.

Two Gemini Neon and two Gemini Helium sessions examined the original manuscript separately. They attacked the star reduction, the missing-edge counts, isomorphism classes and matching reformulation. A separate Neon editorial review prompted explicit treatment of the degree condition, the two distinct matching orbits at budget 20, and diagrams for the rectangle argument and both constructions. AI review of a draft does not certify the final text.

The Lean proofs cover only the agreement lemma for complete arrays and the exclusions of the complete five-by-five and four-by-seven arrays. The mapping is in formalization.yaml. The proof of the global theorem is written mathematics.

This release corresponds to the tag girth14-v1. Please include that tag and a section or page when reporting an issue.
