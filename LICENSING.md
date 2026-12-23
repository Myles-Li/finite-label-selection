# Licensing and attribution

These licenses cover the original contributions to *Unbiased Candidate Selection with Finite Labels and Shared Randomness* to the extent that the project contributors hold and can grant the relevant rights. The same scope applies to the review package where it contains these files.

## Software and Lean proofs

The [MIT License](LICENSE) covers the original program source, Lean proof source and build configuration. This includes the Python scripts, C++ and CUDA sources, command scripts, all `.lean` files, the Lake configuration and toolchain settings. Original executable code examples in the documentation also use MIT. Keep the copyright and permission notices with copies or substantial portions of the software.

## Paper, documentation and figures

The original manuscript in LaTeX, the archived Typst text and the PDF, explanatory Markdown text, and original figures, captions and tables use [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode.en)). This includes the artwork in `paper/profiles.svg`, `paper/saddle.svg`, their vector PDF exports and `loss.svg`. The programs that generate those figures use MIT.

For attribution, credit *[Unbiased Candidate Selection with Finite Labels and Shared Randomness](https://github.com/Myles-Li/finite-label-selection)*, identify the version or commit you used, and link to the source and [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Indicate any changes and retain supplied credits, notices and indications of earlier modifications. Please preserve the distinctions between project contributions and cited work.

## Material outside these grants

- Third-party works, problem statements, quotations, code, fonts, libraries, datasets, model checkpoints, configurations supplied by model providers and tokenizers retain their own terms and attribution. Neither grant changes those terms.
- The paper credits J. Prajapati's [earlier prototype](https://github.com/infinityscroll/speculative-decoding-counterexamples/tree/ded77311d1d233e217dfb25ebcce2a0818eb8e79) for grouping and selective replacement. Its [license](https://github.com/infinityscroll/speculative-decoding-counterexamples/blob/ded77311d1d233e217dfb25ebcce2a0818eb8e79/LICENSE) and the rights in any upstream replay data are separate from this project's grants.
- The [official JMLR style](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) is obtained separately and retains its upstream notices. The preprint starter and the adapted `paper/build.py` and `paper/check_pdf.py` carry the separate MIT notice in [STYLE-LICENSE](paper/STYLE-LICENSE).
- Lean, Mathlib, the document tools and runtime dependencies retain their own licenses. The experiments reference [TinyStories](https://arxiv.org/abs/2305.07759). Model weights, model configurations and the tokenizer are obtained separately.
- These grants do not cover standalone CSV and JSON data, test and benchmark logs, proof checker output or checksum manifests. No additional rights are claimed over facts, mathematical ideas or material already free to use.
