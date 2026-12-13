# Symmetry and Repetition in Two Classes of Permutation Arrays

Sanjit Singh Mehat · Independent Researcher · Research preprint · Archival release v1.0.0

[Manuscript](manuscript/main.pdf) · [Source](manuscript/main.tex) · [Sequence covering section](manuscript/repetition.tex) · [Review and evidence](REVIEW.md) · [Reproduction](supplement/README.md)

Two finite results concern permutations with multiplicities. Every member of URS(10,3) has trivial pure left and pure right stabilizers. Every PSCA(9,3,3) has eighteen distinct rows. No existence conclusion or classification of mixed symmetries follows. The first argument uses four fixed symmetry representatives. The second permits equality throughout its row sorting and excludes the two possible exact multiplicities of a repeated row.

## Rebuild and check

Use pdfLaTeX and latexmk with Latin Modern, microtype, amsthm, booktabs and enumitem. A current TeX Live installation suffices.

~~~sh
shasum -a 256 -c SHA256SUMS  # or sha256sum -c SHA256SUMS
(cd manuscript && latexmk -norc -g -pdf -interaction=nonstopmode -halt-on-error main.tex)
python3 -I -B supplement/check.py --volumes volumes > replay.txt
diff -u supplement/verification.txt replay.txt
~~~

Use Python 3.10 or later, drat-trim and zstd. Allow 6 GB of temporary space. The [complete proof volume](volumes/README.md) is included in this repository and its full release archive. Keep all parts together. The command regenerates six CNFs, checks two PSCA proof traces, and verifies the hashes of all four reassembled URS traces. The [supplement guide](supplement/README.md) includes the short mode and the optional, much longer URS proof replay. No SAT search is needed.

[Second source review](SECOND-REVIEW.md) · [Volume checksums](volumes/SHA256SUMS)

[Provenance](PROVENANCE.md) · [Contributions and verification](CONTRIBUTIONS.md) · [Citation](CITATION.cff) · [BibTeX](CITATION.bib) · [Checksums](SHA256SUMS) · [Rights and third-party notices](RIGHTS.md)

This is a research preprint. No peer review is claimed. No new license is granted for the manuscript, code or data.
