# Rebuild the independent preprint

[LaTeX source](paper.tex) · [Published PDF](output/pdf/finite-labels-en.pdf) · [Calculation checks](README.md)

The manuscript uses the unmodified [JMLR style](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) with the preprint option. The style implies no submission, acceptance or endorsement. Its upstream notices apply. The distribution omits the style itself. The local build helpers derive from the AI4Math 2.0 starter and retain the [MIT notice](STYLE-LICENSE).

## Setup

Install Python 3.11 or newer and Tectonic 0.17.0 on PATH. The reference build used Tectonic 0.17.0+20260731 on Windows. From this directory, install the [PDF audit dependencies](requirements.txt) and retrieve the pinned style once.

```sh
python -m pip install -r requirements.txt
python -B fetch_style.py
```

Alternatively, save the [official file](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) as `jmlr2e.sty` beside `paper.tex`, preserving LF line endings. Both the downloader and the builder check SHA-256 `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3`. No style is downloaded by the offline tests.

## Build and verify

Use a clean copy. The first build may fetch missing TeX resources. Subsequent builds can use `python -B build.py --cached`. The source includes the references. Both vector figure inputs are supplied.

```sh
python -B build.py
python -B check_pdf.py
python -B checks/verify.py
python -B checks/pdf_check.py
```

The builder fixes the build date, uses temporary directories and writes `output/pdf/finite-labels-en.pdf` after compilation succeeds. The reference build reports three underfull horizontal boxes where the official proof environment ends. The printed proof endings were inspected. The checks cover layout, author fields, equation and theorem destinations, comparisons with the earlier text, file hashes and links. Review the rendered pages after any changes.

For a byte comparison with the distribution, keep the checkout unchanged. Run the initial build with `python -B build.py --output preview.pdf` to warm the cache. From the repository root run `python -B check.py --pdf` with the style in place. It rebuilds inside a temporary copy. Different Tectonic versions or TeX resources may yield different PDF bytes.

## Optional figure regeneration

Run `python -B figure.py` and `python -B saddle_figure.py` to regenerate the SVGs. The original plot scripts and numerical checks are unchanged. To export the two vector PDFs, install `typst==0.15.2` and run `python -B vector_figures.py`. This optional step uses bundled fonts. The manuscript itself builds from LaTeX without Typst.
