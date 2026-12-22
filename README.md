# Inverse thresholds for Witsenhausen’s counterexample

**Wentao Li and ChatGPT (OpenAI)** · December 11, 2026 · Revised December 13, 2026

[Paper (PDF)](paper/witsenhausen.pdf) · [Lean statement](Challenge.lean) · [Lean theorem](SolvedProblems/Witsenhausen.lean#L195-L202) · [Proof guide](paper/verification.md) · [LaTeX](paper/witsenhausen.tex) · [Citation](CITATION.cff)

In [Witsenhausen’s two-controller problem](https://doi.org/10.1137/0306011), the first controller can spend energy moving a Gaussian state to make it easier for the second controller to estimate through noise. Which pair of policies minimizes the total cost?

**Theorem 1.1** gives the exact minimum as a limit of rational scores with a two-sided error bound. It selects a globally optimal pair as a limit of finite choices for every positive first-stage weight and initial standard deviation. All optimal pairs arise from infinite paths of the same construction, up to null sets.

For independent standard normals $S,N$, write $f(S)$ for the state after the first action and $-g$ for the second control. For $\lambda,\sigma>0$, the value is

$$
V=\inf_{f,g}\left(\lambda\,\mathbb E[(f(S)-\sigma S)^2]+\mathbb E[(f(S)-g(f(S)+N))^2]\right).
$$

Let $v_n$ be the least score in the complete list at level $n$. For any integer $B\ge 2$ with both parameters in $[1/B,B]$, put $\tau_n=2^{-(n+B+10)^2}$. The proof gives

$$
v_n-2\tau_n^{16}\ \le\ V\ \le\ v_n+\tau_n^{16}.
$$

The construction records where the encoder passes a given output level. A jump in the encoder becomes a constant interval in this inverse threshold. The paper bounds the number of pieces needed on each window, then builds a finite list covering every optimum. Near-minimal scores alone can alternate between distant policies. Requiring agreement across windows makes every fixed prefix of the selected path eventually stabilize, even at a tie.

| What to inspect | Lean source |
|---|---|
| Six theorems with every definition they use, in the original two controls | [Challenge.lean](Challenge.lean) · [Proofs](Solution.lean) |
| The Gaussian law, both controls and the infimum over all measurable policies | [Model](SolvedProblems/WitsenhausenBayes.lean#L14-L20) · [Cost](SolvedProblems/WitsenhausenCost.lean#L12-L19) |
| Equality of both infima and attainment by the returned controls | [Original two-action formulation](SolvedProblems/WitsenhausenControls.lean) · [Axioms](verification/controls.txt) |
| Enclosures for the minimum and a finite pair within $2^{-p}$ | [Certificate](SolvedProblems/WitsenhausenOutput.lean#L28-L44) |
| Selection at ties and the characterization of every optimum | [Conclusions](SolvedProblems/Witsenhausen.lean#L147-L183) · [Convergence and attainment](SolvedProblems/WitsenhausenPaths.lean#L18-L26) |
| Uniform result for every admissible listing and parameter approximation | [`value_selection`](SolvedProblems/Witsenhausen.lean#L184-L191) |

The proof gives a **limit representation**. A cost tolerance fixes a finite level. At ties there is no claimed bound on when a particular policy choice stabilizes. Lean proves a storage bound for the thresholds.

**Executable scope.** For rational parameters the [verified code](SolvedProblems/WitsenhausenExact.lean#L45-L56) scores and minimizes over a supplied complete list. It evaluates the finite decoder exactly on rational inputs and approximates the encoder by certified bisection. Lean proves that a complete list exists. Its generation and the polynomial sign tests for path edges remain outside the executable code. There is no verified running-time bound.

## Earlier and concurrent work

Zixuan He’s [December 4](https://doi.org/10.5281/zenodo.24803503) and [December 10](https://doi.org/10.5281/zenodo.25040082) preprints give certified value bounds and a specified attaining pair for the benchmark $\sigma=5$, $\lambda=1/25$. Zenodo no longer serves these two records. Here the finite path rule selects a convergent sequence for every positive parameter pair. All optimal pairs occur as path limits, up to null sets.

Several other works appeared at about the same time.

* Joseph M. Shunia, *Rational menus and optimal policies for Witsenhausen’s counterexample*, with a [Lean proof](https://github.com/jshunia/autoresearch/tree/92bc83aa2101a38cd76e77697200c143455795a7/ProofAtlas-422/lean) of the value and of optimal controls.
* Kaiqing Zhang, [*A Constructive Solution to Witsenhausen’s Counterexample*](https://doi.org/10.5281/zenodo.25402366), which constructs optimal laws and characterizes all optimal pairs, with a [Lean proof](https://github.com/kzhang66/kzhang66.github.io/tree/f0e003c66effc42237cb3acd7bde676f989f5a29/assets/Lean).
* David Ganz, [*Optimal strategies and exact costs in Witsenhausen’s counterexample*](https://github.com/dgaz52/witsenhausen), which includes an executable solver for rational parameters and a classification of the optima. It cites this manuscript. This repository has no such solver.
* Aram Valafar, [*Global Optimality in Witsenhausen’s Counterexample at the Canonical Benchmark*](https://github.com/Aram-Valafar/witsenhausen-counterexample), on uniqueness and numerical values at the benchmark.
* [*Optimal Transport, Signaling Structure and Global Bounds for Witsenhausen’s Counterexample*](https://arxiv.org/abs/2612.29310), with global bounds for the benchmark.

## Verify

With [elan](https://lean-lang.org/install/) installed, run from the repository root.

```sh
lake exe cache get
lake build
lake env lean verification/Statement.lean
lake env lean verification/Controls.lean
lake env lean verification/Witsenhausen.lean
LEAN_NUM_THREADS=2 lake env leanchecker SolvedProblems Solution
```

To compare [Challenge.lean](Challenge.lean) with [Solution.lean](Solution.lean) on Linux, run `lake comparator --config comparator.json`. The [configuration](comparator.json) lists the six theorems and the permitted axioms. The [metadata](formalization.yaml) records the sources, scope and automation. The [preflight workflow](.github/workflows/palomar-preflight.yml) runs the checks of the [Palomar registry](https://palomar-registry.org).

[Solution.lean](Solution.lean) proves the six theorems from the library. The project pins Lean and Mathlib to **4.35.0**. The [statement checks](verification/Statement.lean) test the public interface. The [axiom audit](verification/Witsenhausen.lean) checks every declaration in the proof modules against `propext`, `Classical.choice` and `Quot.sound`. [Recorded output](verification/axioms.txt) · [Rebuild the paper and run the examples](paper/verification.md#reproduction)

## History

[December 12 paper and Lean proof](https://github.com/VictorLiwentao/witsenhausen-counterexample/tree/f7f1daf22ebe6c677921c6910c137c94a61e05e4) · [December 11 manuscript](https://github.com/VictorLiwentao/math/blob/73dcbc6daecd66bd8026f3d012ab3719b6b17dee/docs/research-notes/witsenhausen-counterexample/witsenhausen.pdf) · [Lean source snapshot](https://github.com/VictorLiwentao/math/tree/d5aed056e3a666b7eca6dfe95c570138e0aa367b/lean/SolvedProblems) · [Wentao Li’s research catalogue](https://github.com/VictorLiwentao/math)

The December 13 revision adds the original-control theorems and compares the benchmark literature. The December 12 revision presents the finite decoder on the original grid and separates storage from running time. The faster search proposed in the earlier manuscript is outside this release. The 90 proof modules are unchanged from the linked Lean snapshot. On December 21 three modules were added. [WitsenhausenControls](SolvedProblems/WitsenhausenControls.lean) holds the original-control proofs, moved from `verification`. [WitsenhausenStatement](SolvedProblems/WitsenhausenStatement.lean) and [WitsenhausenOptima](SolvedProblems/WitsenhausenOptima.lean) connect the self-contained statement to the library. [Release checksums](SHA256SUMS) · [Apache 2.0 license](LICENSE)
