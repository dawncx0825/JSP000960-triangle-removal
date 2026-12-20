# Lean proofs for JSP-000960

Start with [JSP960.lean](JSP960.lean), theorem `JSP960.terminal_results`. The graph law in [Model.lean](OAI/Combinatorics/TriangleRemoval/Model.lean) starts at the complete graph, draws uniformly from the current triangles, deletes all three edges and freezes after there are no triangles. It runs for $\binom n2$ steps, a deterministic upper bound. Every graph in the support of the resulting distribution is triangle-free.

## Verified statements

Write $R$ for the terminal graph, $F$ for its size and $c=1/(2\sqrt2)$.

* OpenAI's sharp terminal leave theorem gives $F/n^{3/2}\to c$ in mean square, in probability and in expectation. [Quantitative](JSP960/Quantitative.lean) derives the two original bounds with explicit quantifiers, including every upper-tail threshold $C>c$.
* [DegreeVariance](JSP960/DegreeVariance.lean) proves $\mathbb E[n^{-1}\sum_v(d_R(v)/\sqrt n-2c)^2]\to0$. Thus for every fixed $\varepsilon,\delta>0$, the probability that more than $\delta n$ vertices have normalized degree outside $2c\pm\varepsilon$ tends to zero.
* [Statistics](JSP960/Statistics.lean) proves that the average common-neighbour count over ordered vertex pairs sampled with replacement converges in probability to $1/2$. It also shows that the discrepancy in the sum of degrees over $S$, divided by $n^{3/2}$, tends to zero uniformly over **all** vertex subsets $S$. The reference value for the sum is $2c\sqrt n\,|S|$.
* [TerminalCut](JSP960/TerminalCut.lean) gives $e_R(S,T)/n^{3/2}-2c|S||T|/n^2\to0$ in probability for arbitrary sequences of disjoint sets. The choices may even be functions of the entire prefix graph, by the joint law in [Predictable](JSP960/Predictable.lean). The following results also control choices made after observing the terminal graph.
* [Spectral](JSP960/Spectral.lean) proves $\|A/\sqrt n - 2cJ/n\|_{\rm op}\to 0$ in probability, where $J$ is all ones. The Lean statement tests the full Euclidean ball of radius $\sqrt n$ using squared lengths.
* [UniformCuts](JSP960/UniformCuts.lean) gives simultaneous additive error $o_{\mathbb P}(n^{3/2})$ on all disjoint sets. For each fixed $\alpha>0$, it gives simultaneous relative error $o_{\mathbb P}(1)$ whenever both sets have size at least $\alpha n$. The independence number is $o_{\mathbb P}(n)$.
* [WalkVariance](JSP960/WalkVariance.lean) controls the entries of $A^3$. The sum of squares of the entries of $A^3/n^{3/2}-(2c)^3 J/n$ tends to zero in probability. [Distances](JSP960/Distances.lean) proves that the proportion of ordered pairs at distance outside $\{2,3\}$ tends to zero in probability. Equal, adjacent and disconnected pairs are included in the exceptional fraction. The definitions use the shortest possible walk length. For nonadjacent distinct vertices the criterion for distance two is a positive codegree.
* [CycleLimit](JSP960/CycleLimit.lean) proves $L^1$ convergence to $1/8$ of both the labelled and induced labelled six-cycle counts divided by $n^3$. Each injection of the cyclically ordered positions is counted. The induced version excludes all nine diagonals.
* [PrefixStructure](JSP960/PrefixStructure.lean) bounds the maximum degree by $2np$ and every distinct-pair codegree by $2np^2$ simultaneously, with failure smaller than every inverse polynomial. Here $p$ is the upstream prefix density.

## New step in the degree proof

The degree square counts ordered incident edge pairs with their intersection multiplicities. An open wedge has three root vertices. Putting the shared vertex first allows the birth-graph proof to run with at most one earlier neighbour at each root. The embedding factor becomes $n(2np)^2$. The resulting collision estimate controls the sum over open wedges. The diagonal and pairs sharing a prefix triangle are bounded separately. This gives an upper bound on the normalized degree second moment. The sharp first moment then identifies its limit. See [SOURCES](SOURCES.md) for provenance.

## From small queries to the sixth moment

[PairReduction](JSP960/PairReduction.lean) detects repeated exposures using subqueries that cover pairs of root edges. [BlockBound](JSP960/BlockBound.lean) charges their errors against fibre multiplicities for forests on at most four vertices with at most three edges. [Family](JSP960/Family.lean) gives a relative estimate for up to 28 query edges under explicit separation, cover and cost hypotheses. It is an average of absolute errors over a family.

[SixCover](JSP960/SixCover.lean) supplies the cover for a six-cycle, using consecutive paths and opposite edge pairs. [TraceUpper](JSP960/TraceUpper.lean) bounds the normalized expected count of all length-six closed walks from above, accounting for repeated vertices and chords. [TraceIdentity](JSP960/TraceIdentity.lean) identifies this count with the sum of squared three-step counts. With $s=2c$, the nonnegative defect
$\operatorname{tr}(A^6)/n^3 - 12s^5F/n^{3/2} + 5s^6$
has vanishing expectation. Completing squares controls the constant vector as well as its orthogonal complement. This gives the spectral and metric conclusions without a general theorem on survival of arbitrary prescribed subgraphs.

## Scope

The open-ended structure question admits several precise formulations. These proofs establish the properties above. The manuscript also treats general fixed subgraphs, joint Poisson limits and precise masses at distances two and three. These stronger statements remain outside the Lean development. No connectivity or diameter bound is claimed.

## Reproduction

Use the pinned Lean toolchain and Mathlib revision. In this directory run the following commands with Python 3.10+.

```sh
lake exe cache get
lake env python3 verify.py --compact
```

The compact verifier reads all 287 upstream sources. The standard modular alternative is `lake build JSP960` followed by `lake env lean Audit.lean`. The [audit](Audit.lean) prints the aggregate statement and the axioms of key dependencies. The compact verifier accepts only propext, Classical.choice and Quot.sound. See [SOURCES](SOURCES.md) for the precise compilation layout.
