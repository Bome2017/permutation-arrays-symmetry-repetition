# URS proof volume · v1.0.0

The four URS(10,3) DRAT proofs are part of the archival release of *Symmetry and Repetition in Two Classes of Permutation Arrays*. All streams are included, including all 18 parts of the largest trace. Retain every suffix. The PSCA traces and all six formula generators are in the [supplement](../supplement/README.md).

From the repository root run

~~~sh
(cd volumes && shasum -a 256 -c SHA256SUMS)
python3 -I -B supplement/check.py --volumes volumes
~~~

The checker concatenates each stream in lexical suffix order, decompresses it, and checks the original byte length and SHA-256. It then releases the temporary space. To verify the four large proofs as well, add --all-drat. The [payload identities](PAYLOAD_CONTENTS.tsv) also document the historical verifier and audit receipt. Historical paths describe their roles in the earlier audit. The reference checker is an external dependency. See [rights](../RIGHTS.md).
