# Finite horizons in pinwheel packing

[Read the preprint](paper/packing.pdf) · [LaTeX source](paper/packing.tex) · [Main Lean statements](lean/Packing.lean) · [Sources and credits](PROVENANCE.md)

This project addresses both parts of [Aarav Jalan's Problem 4, p. 9](https://arxiv.org/pdf/2612.45509v1#page=9). We use the following finite version of pinwheel packing. A task of period **p** must occur in every complete block of **p** days inside the window. Each day permits at most one visit. Equal periods still denote distinct tasks. A task with a longer period than the window has no requirement.

## Main results

* **Failure on a prescribed window.** For every N ≥ 7 the least density of a list that fails to pack N days is **5/6 + 1/(N − 2)**. The minimizing list is (2, 3, N − 2), up to permutation. At N = 9 there is one more, (3, 4, 4, 7). Table 1 gives the six smaller windows.
* **Survival and equality.** Every failing list of density 5/6 + ε with ε < 1/5 satisfies ε > 0 and survives at least 1 + 1/ε days. The paper determines the least density and every minimizing list at each exact finite lifetime.
* **Classification.** Sort periods increasingly and let P be the sum of all reciprocals except the last. For P ≤ 211/252 the failures are precisely the strict extensions of (2, 3), (3, 4, 4) or (3, 4, 7, 9), and 27 further lists. The paper gives every lifetime. A separate application of [the linear-period reduction](https://github.com/dIHlHIb/linear-pinwheel-periods/tree/44e4c22ed74df4afe5d004a94d11da750208811c) constructs short cycles for feasible lists in this domain.
* **Compression.** With a − 1 new tasks of period a, the floor quotient detects perpetual packability. Equation (2) computes the exact finite lifetime, including the loss of information at both ends. For fixed positive quotients first failing at h and fixed nonnegative remainders bounded by ρ, the new first failing day is eventually ah + E. Theorem 3.1 gives the onset bound and monotonicity.

The [provenance note](PROVENANCE.md) contrasts these statements with earlier work. The paper does not claim the original 5/6 theorem, the density isolation radius, or the earlier polynomial-period result.

## Try an instance offline

The constructor needs only Python 3.10 or later. It accepts unsorted positive integer periods with P ≤ 211/252. It rejects inputs outside that domain. Omit `--word` to compute feasibility or lifetime without printing a possibly long schedule.

```sh
python -B verification/construct.py 3 4 7 10 15 --word
python -B verification/construct.py 3 4 10 12 15 504 504 504 --word
python -B verification/construct.py 2 3 300 350
```

The first list lasts 33 days. The second produces a 428-day cycle. The third lasts 301 days. Output labels are one-based in input order, with zero reserved for an idle. The constructor checks each emitted word by its actual visit gaps. Large finite horizons can require equally large explicit output.

## Reproduce the mathematical checks

Run the standard-library verifiers from the project root.

```sh
python -B verification/run.py
```

The offline suite checks every finite certificate and reconstructs the generated Lean source text for comparison. It includes a separate implementation of the cyclic interval inequalities, unpruned finite age sets, small compression and scaling tests, and cycle construction examples. The optional catalogue comparison requires a local copy of the pinned `combined.txt` described in [PROVENANCE.md](PROVENANCE.md).

```sh
python -B verification/run.py --catalogue PATH/TO/combined.txt
```

For a kernel check use the pinned Lean 4.33.1 and Mathlib. In a fresh copy, Lake obtains the dependencies and the cache command retrieves their compiled files. If these are already available locally, run just the build and replay from the same directory. Keep the committed manifest.

```sh
cd lean
lake exe cache get
lake build Packing
lake env leanchecker -v Packing
```

The command `lake build Packing` checks the project from its local source files on the first build. The root prints 27 dependency reports. A clean build of the local project and replay of all 112 local modules succeeded. Only `propext`, `Classical.choice` and `Quot.sound` occurred in those reports. Generated checks use kernel reduction. The project introduces no scheduling axioms. The local dependencies and their cache are outside this archive.

| Mathematical claim | Main declarations under `Packing` |
| --- | --- |
| Finite, periodic and bilateral packings | `product_cycle`, `bilateral_iff` |
| Window threshold, minimizers and exact lifetimes | `threshold`, `window_cases`, `exact_threshold`, `exact_cases` |
| Survival and sharp examples | `survival`, `universal_survival`, `sharp_near`, `sharp_global` |
| Unbounded classification and lifetime rule | `bilateral_classification`, `classified_lifetime`, `every_window`, `band_rule` |
| Sharp cutoff examples | `rectangle_iff`, `critical_extra`, `critical_prefix` |
| Marked words and effective compression | `Compression.word_maximum`, `Compression.finite_max`, `Compression.effective`, `Compression.divisible_lifetime` |
| Remainders | `Compression.Scale.profile_bound`, `Compression.Scale.normalized`, `Compression.Scale.affine` |

The explicit interval-cover formula for E, the fixed-task-count observation and the separate short-period corollary are paper arguments. The Python constructor is tested software. It is outside the Lean proof.

To rebuild the manuscript, run `latexmk -pdf packing.tex` in `paper/` with a TeX installation including New TX.

## Contributions and status

Juan Camilo Osorio-Oviedo initiated this research project, specified the requirements and authorized release after independent review and checks. The lead AI agent developed the mathematics, software and formal proofs and wrote the manuscript. Separate AI reviewers critically examined drafts and repeated decisive calculations. Human mathematical review and journal peer review are pending. This is a research preprint.
