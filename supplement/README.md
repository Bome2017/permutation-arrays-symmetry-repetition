# Reproducing the finite proof record

Use CPython 3.10 or later, zstd, and drat-trim. The historical URS verifier used [drat-trim revision 2e3b2dc](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985). Its drat-trim.c SHA-256 is d834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee. Compile that source with its documented build or specify an installed binary via --checker. No solver is required. All commands here run from the supplement directory.

~~~sh
python3 -I -B check.py
python3 -I -B check.py --volumes ../volumes
python3 -I -B check.py --volumes ../volumes --all-drat
~~~

Select one mode. The first regenerates all six CNFs, verifies their digests and the two PSCA DRAT proofs. The second additionally concatenates and decompresses the four split URS traces one at a time and compares the resulting bytes to the independent audit identities. The third actually checks all six traces. Allow 6 GB temporary storage, additional memory for drat-trim and hours for the long proof. No SAT search is launched. The stored verification.txt in this directory is the second mode. The archival checks used the historical acceptance records for the four lengthy URS proofs.

The companion [volume](../volumes/README.md) contains the four compressed URS traces. Use the whole volumes folder. From that folder, shasum -a 256 -c SHA256SUMS verifies the compressed parts. The columns of urs/PAYLOAD_CONTENTS.tsv refer to the historical payload, including the original checker's identity. The old binary and raw local command lines are not required. The present supplement regenerates the formulas in a temporary directory. The path-neutral extract in urs/verification.txt preserves the original four positive checker outputs and mismatched negative control.

## Formal part

The sources under urs/payload and lake-manifest.json are the archived Lean project. Use Lean 4.28.0 with the exact Mathlib revision 8f9d9cff6bd728b17a24e163c9402775d9e6a365. With installed matching dependencies, run

~~~sh
python3 -I -B urs/lean_audit.py /path/to/built/.lake/packages
~~~

The packages directory must contain the Git checkouts named by urs/payload/lake-manifest.json with their built Lean libraries. The script checks each HEAD and tracked differences and compiles the project in temporary storage. To provision dependencies, run lake exe cache get inside a fresh copy of urs/payload with its committed manifest and use that copy's .lake/packages. No lake update. The structural conclusions take explicit exclusion premises. Neither CNF semantics nor checker soundness is a Lean theorem here.

The preserved quotient encoder originated as a positive-search restriction. Its warning about unrestricted existence is important. Its restriction becomes complete **for the fixed stabilizer** through the free-action and normalization argument in the article. No inference of unrestricted nonexistence is used.
