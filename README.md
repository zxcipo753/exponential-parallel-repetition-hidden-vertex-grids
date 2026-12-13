# Exponential Parallel Repetition from Hidden Vertex Grids

Peiwei Wu and Qian Peng

## Reading the paper

The manuscript is self-contained in `paper/main.tex`, including the bibliography. Compile from this directory with Tectonic.

```sh
tectonic --keep-logs paper/main.tex
```

Theorem 1 uses the number of accepting answer triples at one question. Theorem 9 measures the power of this parameter for full diagonals of the specified binary presentation. Theorems 2, 10 and 14 concern the single column test of Theorem 5. These restrictions on the test leave room for the product transfer of Theorem 11 and the explicit bound in Corollary 12. The mathematical proofs can be read without running any code.

## Finite checks

The five scripts use the Python standard library (Python 3.8 or later). Run each command from this directory. Some of the older exhaustive examples are substantially larger than the boundary tests.

```sh
python3 -I -B verify/verify_boundaries.py
python3 -I -B verify/verify_grid.py
python3 -I -B verify/verify_slices.py
python3 -I -B verify/verify_hidden_grid.py
python3 -I -B verify/verify_tensor_and_conditioning.py
```

- `verify_boundaries.py` enumerates connected labeled bipartite graphs with side sizes 3 by 3 and 3 by 4. It checks the proposed rectangle covers on the positive side and solves parity equations for families of rectangles with prescribed common letters on the negative side. It tests the three-corner game and checks the marked-edge construction on a triangle and a four-vertex path with unequal grid sides. It verifies the exhibited feasible extensions, without optimizing over all tests.
- `verify_grid.py` includes the two binary linear systems for the incidence-parity game on the 19-question slice. The diagonal system has 19,675 equations, 6,720 unknowns and rank 5,467. The port system has 990 equations, 882 unknowns and rank 623. Decoded replies are checked on each generated play. Theorem 10 independently explains both outcomes.
- `verify_slices.py` includes the endpoint example, small exposed graphs, deletion witnesses and agreement diagnostics. The agreement diagnostics at exponent two do not certify the strict hypercontractive estimate.
- `verify_hidden_grid.py` includes small repeated games, collisions and a cycle sampler. `verify_tensor_and_conditioning.py` includes moment identities, conditioning examples and checks on small slices.

The record in `verify/verification_summary.json` gives the script digests and recorded standard output. The boundary tests were run in isolated mode. The output records for the four unchanged programs come from the accompanying original checks. The script digests were computed from the files in this package. These finite tests do not certify statements quantified over all games, sizes or strategies.

## Lean statements and archive

The project uses the toolchain in `lean4/lean-toolchain` and has no Mathlib dependency. The statements in `lean4/HiddenBitGrid/SpecGate.lean` give the precise quantifiers, rate identities and examples. The two game bounds quantify over deterministic whole-word strategies and natural repetition lengths, including zero.

| Paper | Scope in the library |
| --- | --- |
| Lemma 4 | Uniform finite vertex spaces with a common side length. The vertex alphabets may differ. |
| Theorem 5 | A uniform column-counting lemma, assuming the implication from success to the local events and the conditional bounds for those events. |
| Theorem 7 | The counting inequality for a uniform latent space. Each witness bundles an injective list of names and its own tag map. The missing-name condition is a hypothesis. |
| Theorem 1 | Rational law and a positive rational thinning parameter at most one dominated as in Lemma 3. The bound uses the product of the three answer-set sizes and the rational base displayed under “Scope of the verification”. |
| Corollary 8 | Collapsed-diagonal triangles on at least two vertex values with one diagonal class. Off-diagonal labels are injective and disjoint from the diagonal label. The rational law is given on the ambient question product and dominates the scaled pushforward. A law on the image can be extended by zero. |

The accepting-answer refinement, general real laws, characterizations, optimality for the test, product arguments and slice results have paper proofs. The library does not formalize those extensions. For a group example, verifying the hypotheses of the collapsed triangle model from the quotient description is a separate mathematical step.

Build and inspect the axiom dependencies locally with Lean.

```sh
cd lean4
lake build
lake env lean CheckAxioms.lean
```

The preserved `verification/kernel-receipt.json` refers to the source and export used for the recorded kernel runs. Five module headers or documentation comments were edited for clarity. In `verification/source-map.json`, each module has an original digest, a delivered digest and a digest after removal of block comments. The latter agrees for both copies. The file also records the axiom sets printed for the thirteen targets using the original modules. The axiom query file is separate from the library.

The compressed export is unchanged. Its uncompressed SHA-256 is `0041186e402665c2bf678f2b20a098c1a277675d96e3d82241d6d1f881bc2558`. With the corresponding external checker binaries installed, the archived export can be replayed from `lean4/`.

```sh
gzip -dc verification/hidden-bit-grid.ndjson.gz > verification/hidden-bit-grid.ndjson
leanchecker --from-export verification/hidden-bit-grid.ndjson
leanchecker-paranoid --from-export verification/hidden-bit-grid.ndjson
nanoda_bin verification/nanoda.json
```

The recorded checks apply to this export. Replaying it checks the archived declarations independently of any subsequent build.

## License

The paper and accompanying prose are available under CC BY 4.0. The code is available under the MIT license. See `LICENSE`.
