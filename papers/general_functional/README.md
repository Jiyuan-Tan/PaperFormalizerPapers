# Corrected paper — general_functional

Ready to submit as far as the mechanical checks go; 33 item(s) to check are listed in `corrected_paper/TODO.md`.

- `corrected_paper/` — the paper as it reads after the corrections: the author's own source (class, preamble, bibliography, figures, file layout), with each corrected statement, proof step and proof written in place of the printed one. Main file `corrected_paper/main_arxiv.tex`; compiled: `corrected_paper/main_arxiv.pdf` (118 pages). The readings and bookkeeping conditions of the formalization are not in it (`REPORT.md` and the page list them).
- `corrected_paper/TODO.md` — what remains before submitting, each item with its file and line.
- `REPORT.md` — what was wrong, what was done about it, and what was proved in Lean.
- `MATCH.md` — each result beside its Lean declaration, phrase by phrase.
- `page/page.json` — the paper's page as PaperFormalizer's reader draws it (the statements as corrected, the notes, each result's verdict and its Lean), as data.
- `lean/` — the Lean code, a standalone project to send to whoever checks it (`lean/README.md`: how to build it); self-contained.
- `f4_seal.json` — the two reviewers' verdicts on each Lean statement, under the code `51aeaadfa3af78b630023a6ed36d4f044935169750697b020f4d5777f8d5ea05`, with the hash of every file of `lean/`, `corrected_paper/` and `page/`; `paperformalizer seal` checks it. The files at this directory's root (`REPORT.md`, `MATCH.md`, `bundle.json`, this file) are outside the seal. `f4_reviews.log` — what the two reviewers answered at each review pass of the run, earlier passes included.

What is checked is the paper's results: each corrected statement and proof, and every result that depends on one. The prose around them is the authors', as printed.
