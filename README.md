# Rational approximation and the slow-coloring gap

[Paper](paper/Slope.pdf) · [TeX](paper/Slope.tex) · [Theorems](Slope/Results.lean) · [Metadata](formalization.yaml) · [Data](profile.csv)

For $x\ge 1$, put $s=\lfloor x^2 n\rfloor$. Write $\sigma$ for the optimal score in the slow-coloring game and let

$$D_x(n)=n+s+2\sqrt{ns}-\sigma(K_{n,s}).$$

Why do $K_{n,n}$ and $K_{n,2n}$ behave differently? The smallest denominator of a fraction close to $x$ controls how many vertices Lister needs to mark.

* $D_x(n)=\Theta_x(n^{1/3})$ exactly when $x$ is irrational with finite [irrationality base](https://arxiv.org/abs/math/0406300). Equivalently, there are integers $A\ge1$ and $h\ge0$ with $|x-p/q|\ge 2^{-Aq-h}$ for all nonnegative integers $p$ and positive integers $q$.
* If $x$ is irrational, then $D_x(n)=o((n\log^2 n)^{1/3})$. The gap returns to the cube-root scale infinitely often. We exhibit an irrational for which $D_x(n)^3/n$ is unbounded.
* If $x=p/q$ in lowest terms and $1\le x\le K$, then $D_x(n)^3$ has order $n\log^2 n/q^2$. Comparison constants depend only on $K$. The starting point may depend on the fraction.

These statements include the diagonal result from [the companion paper](https://github.com/lostden/slow-coloring-gap/tree/v1.0.0) and a cube-root estimate for every rational aspect ratio that is not the square of a rational number. The limiting constant for $K_{n,2n}$, or even whether the normalized gap converges, remains undetermined here.

## Checking the formalization

With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

~~~sh
lake exe cache get
lake build Slope
lake env leanchecker --verbose Slope
~~~

Lean 4.35.0 and Mathlib are pinned. [Slope.lean](Slope.lean) prints the axioms of all fourteen targets. The proof library uses no placeholders and the targets depend only on propositional extensionality, classical choice and quotient soundness. [Challenge.lean](Challenge.lean) is a separate file with intentional placeholders for the comparison workflow. No proof module imports it. [comparator.json](comparator.json) lists the declarations to compare.

[Results](Slope/Results.lean) states the results for a sequence defined by the optimal scores on actual finite graphs. Existence and uniqueness are part of the proofs. The asymptotic statements use cubes, explicit thresholds and binary lengths. The formal criterion is inequality (1) of the paper. The comparison with Sondow's definition is explained in the paper.

| Result | Module | Declaration |
| --- | --- | --- |
| Existence and uniqueness of the game score | [Value](Slope/Value.lean) | Slope.exists_score |
| Game recurrence | [Value](Slope/Value.lean) | Slope.recurrence |
| Uniqueness of the sequence of gaps | [Results](Slope/Results.lean) | Slope.ray_value |
| Theorem 1, universal lower bound | [Results](Slope/Results.lean) | Slope.floor_bound |
| Theorem 1, cube-root criterion | [Results](Slope/Results.lean) | Slope.criterion |
| Theorem 1, characterization of irrational slopes | [Results](Slope/Results.lean) | Slope.strict_order |
| Theorem 1, small values along a subsequence | [Results](Slope/Results.lean) | Slope.recurring |
| Theorem 2, quantitative upper bound | [Results](Slope/Results.lean) | Slope.bounded_upper |
| Theorem 2, quantitative converse | [Results](Slope/Results.lean) | Slope.unbounded_lower |
| Theorem 3, rational slopes | [Results](Slope/Results.lean) | Slope.rational_bounds |
| Corollary 4, rational size ratios | [Results](Slope/Results.lean) | Slope.rational_ratio |
| Corollary 4, ratio two | [Results](Slope/Results.lean) | Slope.twice |
| Sample forced by a good rational approximation | [Results](Slope/Results.lean) | Slope.lower_sample |
| The explicit exceptional slope | [Results](Slope/Results.lean) | Slope.exceptional_example |

## Version 1.0.1

The paper and all fourteen theorem statements are unchanged from version 1.0.0. The two integer sequences defining the exceptional slope now use explicit natural number recursion. This avoids a mismatch in a compiler-generated helper reported by Comparator in [the first preflight](https://github.com/lostden/slow-coloring-rational-approximation/actions/runs/52596167989). The resulting equations hold by reflexivity. The PDF still links to the original release.

## Reproducing the figure

Each C99 program computes an entire table up to part sizes 6,400 and 25,600, and prints the final row beginning at the diagonal. Each uses about 313 MiB and may take several minutes. The programs search in opposite directions through the possible moves. The second also uses doubling and bisection for the score.

~~~sh
cc -O3 -std=c99 profile.c -o profile
cc -O3 -std=c99 check.c -o check
./profile > first.csv
./check > second.csv
python verify.py first.csv second.csv
~~~

The optional compiler flag `-DHEADERLESS_CRT` is for the Windows Lean toolchain without standard headers. Run the Python script with no arguments for a quick test of the bundled table. It checks the threshold rule against a search by crossing for all 40,000 positive pairs through 200 and against direct enumeration of every mark for the 1,600 pairs through 40. The script lists the 81 square sizes used for Figure 1. No computed values enter the proofs.

## Provenance and licenses

Manas Agarwal directed the project. OpenAI Codex (GPT-6) selected the questions, searched the literature, developed the arguments, wrote the code and formal proofs and drafted the preprint. This work has not undergone peer review.

The 26 modules Game, Value, Join, Opening, Rise, Rate, Scale, Round, Lower, Weights, Bipartite, Loss, Window, Deficit, Size, Margins, Tier, Approx, Den, Cluster, Safe, Drop, Clip, Discount, Frame, Universal are adapted from [the companion project](https://github.com/lostden/slow-coloring-gap/tree/v1.0.0) under Apache 2.0. They use the Slope namespace. The new estimates also adapt parts of the earlier counting, strategy and exponential arguments. The first numerical program adapts its monotone search.

Code is available under [Apache 2.0](LICENSE). The paper and its TeX source are released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
