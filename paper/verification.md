# From the scalar Gaussian problem to the Lean theorem

[Paper](witsenhausen.pdf) · [Self-contained statement](../Challenge.lean) · [Proofs of the statement](../Solution.lean) · [Statement checks](../verification/Statement.lean) · [Axiom report](../verification/axioms.txt)

## The model

Take independent standard normal variables $S,N$. Write $x_0=\sigma S$, $x_1=x_0+u_1(x_0)$, $z=x_1+N$, and $x_2=x_1+u_2(z)$. The objective is $\lambda\,\mathbb E[u_1(x_0)^2]+\mathbb E[x_2^2]$. For the convention with a squared weight, set $\lambda=k^2$. For a weight written as $k$ directly, set $\lambda=k$.

For $\sigma>0$ the first controller and the encoder are interchangeable via
$f(s)=\sigma s+u_1(\sigma s)$ and $u_1(x)=f(x/\sigma)-x$. The sign convention for the second controller is $g(z)=-u_2(z)$. Both transformations preserve Borel measurability. Thus the cost used in Lean is

$$
J(f,g)=\lambda\,\mathbb E[(f(S)-\sigma S)^2]+\mathbb E[(f(S)-g(f(S)+N))^2].
$$

[`normal` and `Policy`](../SolvedProblems/WitsenhausenBayes.lean#L14-L20) use the standard Gaussian and all measurable real functions. [`estimation`, `cost` and `value`](../SolvedProblems/WitsenhausenCost.lean#L12-L19) use iterated independent Gaussian expectations, nonnegative extended costs and the infimum over both policies. [`value_finite`](../SolvedProblems/WitsenhausenFinite.lean#L28) justifies passing to a real value for the error inequalities. The global attainment equality uses the original extended cost. Every observation law has strictly positive density, so a Lebesgue-null change of the second controller has no effect.

### Translating the minimizer back to actions

[WitsenhausenControls](../SolvedProblems/WitsenhausenControls.lean) defines the cost directly on a state of variance $\sigma^2$ and an independent unit Gaussian. The substitutions preserve the cost even for policies with infinite expected loss. The inequalities between infima follow by applying one substitution in each direction. The proof of **selected_controls** then uses the actual limit of the selected finite paths. Its hypotheses are only positivity of the two parameters. [Axiom output for the four theorems](../verification/controls.txt).

### The self-contained statement

[Challenge.lean](../Challenge.lean) imports only Mathlib. It states the results for the two original controls and contains every definition that they use, in the namespace `WitsenhausenProblem`. [WitsenhausenStatement](../SolvedProblems/WitsenhausenStatement.lean) repeats these definitions for the proofs. [WitsenhausenOptima](../SolvedProblems/WitsenhausenOptima.lean) proves that they agree with the definitions of the library, then derives the six theorems from `value_selection`.

| Theorem in Challenge.lean | Content |
|---|---|
| `construction_exists` | A box, parameter approximations and a complete list exist for all $\lambda,\sigma>0$. |
| `minimum_cost` | The minimum is finite, with the two-sided bound and the limit of the least scores. |
| `near_optimal_controls` | A threshold of least score gives Borel controls with excess cost at most $2^{-(n+1)^2}$ at Lean level $n$. |
| `selected_controls_optimal` | The first paths converge and their limit gives an optimal pair. Uniqueness is not assumed. |
| `infinite_path_optimal` | Every infinite path gives an optimal pair. |
| `optimal_controls_iff` | A Borel pair is optimal exactly when it comes from an infinite path, up to null sets. |

## What is quantified

Read [`positive_parameters`](../SolvedProblems/Witsenhausen.lean#L195-L202) first. The only hypotheses are $\lambda>0$ and $\sigma>0$. The proof supplies an integer box, rational approximations and a complete finite catalogue. Rational inputs can be retained exactly. The stronger [`value_selection`](../SolvedProblems/Witsenhausen.lean#L184-L191) works with **any** box, listing and inputs satisfying the definitions. One may fix these before searching.

* [`ParameterBox`](../SolvedProblems/WitsenhausenGrowth.lean#L11-L16) bounds both parameters between $1/B$ and $B$. [`Inputs`](../SolvedProblems/WitsenhausenInputs.lean#L21-L27) bounds the errors on $\lambda,\sigma$ by $\tau^{32}$ and the density constant by $\rho$.
* [`Catalogue`](../SolvedProblems/WitsenhausenCatalogue.lean#L17-L22) requires that the decoded finite list consist of exactly the [admissible thresholds](../SolvedProblems/WitsenhausenRetention.lean#L18-L24). Repeated entries are harmless. [`catalogue_exists`](../SolvedProblems/WitsenhausenCatalogue.lean#L22) supplies a listing by finiteness. No optimal policy or score estimate is an input to the public theorem.
* In [`height` and `tauQ`](../SolvedProblems/WitsenhausenScores.lean#L11-L14), Lean index $j$ is paper level $n=j+1$. Thus $\tau_n=2^{-(n+B+10)^2}$. The [minimum score](../SolvedProblems/WitsenhausenScores.lean#L69-L74) is over the complete finite list. [`scores_eq`](../SolvedProblems/WitsenhausenInputs.lean#L58-L64) identifies each valid rational score with the specified [polynomial-integral formula](../SolvedProblems/WitsenhausenScoring.lean#L14-L16).

## Proof map

Names below are in the `Witsenhausen` namespace. The paper and Lean occasionally use different intermediate arguments. For instance the written existence proof uses monotone rearrangement. Lean extracts a limit of monotone best responses.

| Manuscript | Lean declarations and purpose |
|---|---|
| Sections 1 and 2, attainment | [`estimation_split`](../SolvedProblems/WitsenhausenCost.lean#L52) gives the squared-error decomposition. [`exists_optimal`](../SolvedProblems/WitsenhausenExistence.lean#L38) gives attainment. [`optimal_representation`](../SolvedProblems/WitsenhausenRepresentation.lean#L97) applies to every optimum. |
| Lemma 2.1 | [`inverse_threshold`](../SolvedProblems/WitsenhausenStructure.lean#L52) identifies the derivative of the convex minorant, its inverse, the distribution identity and the behavior on gaps. |
| Lemma 2.2 | [Jensen bound](../SolvedProblems/WitsenhausenJensen.lean) and [`counting_skipped_intervals`](../SolvedProblems/WitsenhausenPartition.lean#L41) give at most $256R^2$ pieces with the growth tests. |
| Proposition 3.1 | [`Grid.Word`](../SolvedProblems/WitsenhausenWord.lean#L13) specifies right-sided joins. [`Grid.uniform_approximation`](../SolvedProblems/WitsenhausenCoverage.lean#L95) produces one word with threshold error at most $\tau^{60}$, encoder $L^2$ error at most $\tau^{28}$ and excess reduced cost at most $\tau^{26}$. |
| Lemma 4.1 | [`Score.score_error`](../SolvedProblems/WitsenhausenScoring.lean#L84) controls the full approximation, including small denominators. [`Score.rational_score`](../SolvedProblems/WitsenhausenRationalScore.lean#L100) establishes rationality. [`Score.scores_accurate`](../SolvedProblems/WitsenhausenInputs.lean#L64) proves the uniform $\tau^{16}$ estimate for the actual scores. |
| Section 5.1, value | [`Accurate.certificate`](../SolvedProblems/WitsenhausenScores.lean#L109) gives $v_n-2\tau_n^{16}\le V\le v_n+\tau_n^{16}$. The explicit bound and [decay of $\tau_n$](../SolvedProblems/WitsenhausenScores.lean#L32) determine the exact limit. The paper's series is the telescoping form of this bound. |
| Section 5.1, finite policies | [`Score.certified_minimum`](../SolvedProblems/WitsenhausenOutput.lean#L41) applies to every score minimizer. Its [certificate](../SolvedProblems/WitsenhausenOutput.lean#L28-L39) includes the rational enclosure, positivity of the denominator inside the observation window and an excess cost at most $2^{-p}$ for $p\le n^2$ using the [finite decoder](../SolvedProblems/WitsenhausenDecoder.lean#L14). |
| Section 5.2, selection | [`Tree.paths`](../SolvedProblems/WitsenhausenTree.lean#L21-L28) builds finite paths. [`Tree.first` and `Tree.stabilizes`](../SolvedProblems/WitsenhausenTree.lean#L104-L108) select the first path in lexicographic order and prove eventual constancy at each fixed index. [`Tree.first_converges`](../SolvedProblems/WitsenhausenSelection.lean#L75) controls the last entries. |
| Proposition 5.1 | [`Converges`](../SolvedProblems/WitsenhausenPaths.lean#L18-L26) requires locally uniform threshold and posterior convergence, almost sure and mean-square encoder convergence, measurability and exact optimality. The fields [`selected`, `paths` and `complete`](../SolvedProblems/Witsenhausen.lean#L164-L173) cover the selected sequence, every infinite path and every optimal Borel pair. |
| Section 5.3, stopping | [`Accurate.test_sound`](../SolvedProblems/WitsenhausenStopping.lean#L55) needs no uniqueness. [`Accurate.termination`](../SolvedProblems/WitsenhausenStopping.lean#L84) assumes uniqueness of the optimal encoder up to Gaussian null sets. |

## Executable arithmetic

[Piece trees](../SolvedProblems/WitsenhausenProgram.lean#L15-L30) encode rational polynomials separated by rational cuts. [`Score.Exact.listed`](../SolvedProblems/WitsenhausenExactScore.lean#L57) proves that for any permitted approximations, evaluating any ordered representation of a listed threshold yields exactly the score used by the path theorem. The real integral formula and its rational implementation are connected by [`scoreQ_eq`](../SolvedProblems/WitsenhausenExactScore.lean#L45).

For rational parameters, [`runScore`](../SolvedProblems/WitsenhausenExactSearch.lean#L24) includes a [rational approximation of the density constant](../SolvedProblems/WitsenhausenExactNormalizer.lean#L17). [`searchQ`](../SolvedProblems/WitsenhausenExactSearch.lean#L60-L72) minimizes over a nonempty list. Its guarantee requires that each input be ordered and admissible and that every admissible threshold be represented. [`rational_output`](../SolvedProblems/WitsenhausenExact.lean#L45-L56) proves existence of such lists, then a certificate for **every** such input. On rational arguments [`encoderQ`](../SolvedProblems/WitsenhausenExactEncoder.lean#L48-L52) has error at most $R/2^k$ after $k$ bisections and [`decoderQ`](../SolvedProblems/WitsenhausenExactCells.lean#L19) evaluates the finite decoder exactly. These evaluations concern the finite pair, distinct from the optimal limiting pair.

[Six executable tests](../verification/Witsenhausen.lean#L99-L112) exercise polynomial integration, right-sided cuts, encoder bisection, piecewise integration, the density constant and a single geometric cell. They do not enumerate a whole level.

## Ties and scope

At each level, the tree retains all words within $\tau_n^{12}$ of the minimum score. The [edge test](../SolvedProblems/WitsenhausenCatalogue.lean#L81-L86) bounds the distance between consecutive thresholds by $\tau_n^{48}$ on the smaller window. Every optimum has approximants satisfying both tests. This is what supplies arbitrarily long paths without making the optimum an input to the selection rule.

At depth $m$ the rule uses the **last word** of the lexicographically first length-$m$ path. Its earlier choices may change with $m$. At any fixed depth there are only finitely many prefixes and the surviving sets decrease. Once a prefix stabilizes, the summable edge bounds control every continuation on its window. There is no claim of a known stabilization depth at a tie.

[`Grid.description_bits`](../SolvedProblems/WitsenhausenBits.lean#L66) gives a code of length $C_B p^2$ for the threshold at $n=\lceil\sqrt p\rceil$. The existence proof for the lists and the decision of the edge inequality use classical operations. Arbitrary real inputs are represented by permitted rational approximations. The proof supplies no implementation of the full enumeration or the polynomial sign tests, and no bit-operation bound. The [December 11 draft](https://github.com/VictorLiwentao/math/blob/73dcbc6daecd66bd8026f3d012ab3719b6b17dee/docs/research-notes/witsenhausen-counterexample/witsenhausen.pdf) discussed a faster search in its Section 6. References to Section 6 in the unchanged Lean comments refer to that version. The finite decoder now appears in Section 5.1.

## Earlier benchmark results

Zixuan He’s [December 4](https://doi.org/10.5281/zenodo.24803503) and [December 10](https://doi.org/10.5281/zenodo.25040082) preprints give certified value bounds and a specified attaining pair for the benchmark $\sigma=5$, $\lambda=1/25$. Here the finite path rule selects a convergent sequence for every positive parameter pair. All optimal pairs occur as path limits, up to null sets. Zenodo no longer serves these two records. The [README](../README.md#earlier-and-concurrent-work) lists other work from the same period.

## Reproduction

From the repository root with [elan](https://lean-lang.org/install/) installed, run

```sh
lake exe cache get
lake build
lake env lean verification/Statement.lean
lake env lean verification/Controls.lean
lake env lean verification/Witsenhausen.lean
LEAN_NUM_THREADS=2 lake env leanchecker SolvedProblems Solution
```

The [toolchain](../lean-toolchain) is Lean 4.35.0. The [manifest](../lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679) and the transitive dependencies. The build imports all 93 proof modules. The [public-interface tests](../verification/Statement.lean) check the cost and the policy space by definitional equality, then check the result types for arbitrary inputs. The [audit](../verification/Witsenhausen.lean) prints the axioms of the principal theorems and inspects every declaration in the proof modules, including generated and private declarations. It then visits everything that these declarations use. It permits only `propext`, `Classical.choice` and `Quot.sound`. The [recorded run](../verification/axioms.txt) started from 1,603 declarations. The last command replays all project modules and the public import against their compiled dependencies. To replay all imports including Mathlib from an empty environment, the optional command is `lake env leanchecker --fresh Solution`.

The original-action theorems are part of the library, so the same command replays them. To compare the output of their audit, run

```sh
lake env lean verification/Controls.lean | cmp - verification/controls.txt
```

The comparison of [Challenge.lean](../Challenge.lean) with [Solution.lean](../Solution.lean) needs Linux. Run `lake comparator --config comparator.json`.

The [example calculations](../verification/check.py) use Python 3.12 and mpmath 1.3.0. They compare inverse integrals with direct calculations and include a delayed prefix change. They exercise specific identities independently of the global proof. The paper uses pdfLaTeX with the AMS, Latin Modern, microtype, mathtools, booktabs, geometry, TikZ and hyperref packages.

```sh
python -m pip install mpmath==1.3.0
python verification/check.py
sh paper/build.sh
```

[Example output](../verification/check.log) · [Build script](build.sh) · [Source](witsenhausen.tex) · [Upstream Lean development](https://github.com/VictorLiwentao/math/tree/d5aed056e3a666b7eca6dfe95c570138e0aa367b/lean/SolvedProblems)
