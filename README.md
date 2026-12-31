# Sharp reversal gaps for random edge covers of 2-regular graphs

Jin Xu · [Preprint v4](https://doi.org/10.5281/zenodo.25830457) · [Proof repository](https://github.com/XenoAmess/coupon-reversals-v4-palomar) · MIT License

Additional Lean lemmas for the comparison of edge cover probabilities. Each target and its hypotheses are given in the independent statement file.

The scope is limited to the declarations listed in theorems.json. Conditional estimates keep all displayed assumptions. This package alone does not establish the full asymptotic statements of the preprint.

Run lake build with the pinned toolchain. The comparator selects 147 statements.
Theorems are indexed by their names in [theorems.json](theorems.json), with
lines in the original sources, [Challenge](Challenge.lean) and [Solution](Solution.lean).
Challenge contains placeholders only for those statements. Solution provides
the proofs. The manual workflow requests a full mechanical preflight.
This snapshot does not record a verification outcome or formal registration.

For a prerequisite in an imported library, proof_module names the file containing the indexed proof line.
