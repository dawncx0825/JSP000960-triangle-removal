# Lean proofs for JSP-000960

Start with [JSP960.lean](JSP960.lean), theorem `JSP960.terminal_results`. The graph law in [Model.lean](OAI/Combinatorics/TriangleRemoval/Model.lean) starts at the complete graph, draws uniformly from the current triangles, deletes all three edges and freezes after there are no triangles. It runs for $\binom n2$ steps, a deterministic upper bound. Every graph in the support of the resulting distribution is triangle-free.

## Verified statements

Write $R$ for the terminal graph, $F$ for its size and $c=1/(2\sqrt2)$.

* OpenAI's sharp terminal leave theorem gives $F/n^{3/2}\to c$ in mean square, in probability and in expectation. [Quantitative](JSP960/Quantitative.lean) derives the two original bounds with explicit quantifiers, including every upper-tail threshold $C>c$.
* [DegreeVariance](JSP960/DegreeVariance.lean) proves $\mathbb E[n^{-1}\sum_v(d_R(v)/\sqrt n-2c)^2]\to0$. Thus for every fixed $\varepsilon,\delta>0$, the probability that more than $\delta n$ vertices have normalized degree outside $2c\pm\varepsilon$ tends to zero.
* [Statistics](JSP960/Statistics.lean) proves that the average common-neighbour count over ordered vertex pairs sampled with replacement converges in probability to $1/2$. It also shows that the discrepancy in the sum of degrees over $S$, divided by $n^{3/2}$, tends to zero uniformly over **all** vertex subsets $S$. The reference value for the sum is $2c\sqrt n\,|S|$.
* [TerminalCut](JSP960/TerminalCut.lean) gives $e_R(S,T)/n^{3/2}-2c|S||T|/n^2\to0$ in probability for arbitrary sequences of disjoint sets. The choices may even be functions of the entire prefix graph, by the joint law in [Predictable](JSP960/Predictable.lean). The cut theorem does not take a maximum after observing the terminal graph.
* [PrefixStructure](JSP960/PrefixStructure.lean) bounds the maximum degree by $2np$ and every distinct-pair codegree by $2np^2$ simultaneously, with failure smaller than every inverse polynomial. Here $p$ is the upstream prefix density.

## New step in the degree proof

The degree square counts ordered incident edge pairs with their intersection multiplicities. An open wedge has three root vertices. Putting the shared vertex first allows the birth-graph proof to run with at most one earlier neighbour at each root. The embedding factor becomes $n(2np)^2$. The resulting collision estimate controls the sum over open wedges. The diagonal and pairs sharing a prefix triangle are bounded separately. This gives an upper bound on the normalized degree second moment. The sharp first moment then identifies its limit. See [SOURCES](SOURCES.md) for provenance.

## Scope

The open-ended structure question admits several precise formulations. These proofs establish the properties above. The stronger manuscript statements on general fixed subgraphs, Poisson laws, distances, operator norm and simultaneous terminal cuts remain outside this theorem.

## Reproduction

Use the pinned Lean toolchain and Mathlib revision. In this directory run the following commands with Python 3.10+.

```sh
lake exe cache get
lake env python3 verify.py
```

The compact verifier reads all 287 upstream sources. The standard modular alternative is `lake build JSP960` followed by `lake env lean Audit.lean`. The [audit](Audit.lean) prints the aggregate statement and the axioms of key dependencies. The compact verifier accepts only propext, Classical.choice and Quot.sound. See [SOURCES](SOURCES.md) for the precise compilation layout.
