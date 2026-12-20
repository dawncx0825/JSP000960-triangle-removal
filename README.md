# Fixed subgraphs, distances and cuts in random triangle removal

[Paper (PDF)](paper/terminal-structure-revised.pdf) · [TeX](paper/terminal-structure-revised.tex) · [Lean theorem](lean/JSP960.lean#L21-L62) · [Verification](lean/README.md#reproduction) · [JSP-000960](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0901-1000.md#JSP-000960) · [Erdős 1155](https://www.erdosproblems.com/1155)

Start with the complete graph, choose a remaining triangle uniformly and delete all three of its edges. Repeat until no triangle remains. We submit this manuscript as a complete mathematical solution to both parts of JSP-000960. The same fixed-subgraph theorem yields the sharp edge count and the typical structure of the final graph.

## Results

* **Theorem 1, pp. 1 and 8–9.** For every fixed triangle-free simple graph with $b$ edges on prescribed distinct labels, both containment and induced occurrence have probability asymptotic to $(2n)^{-b/2}$. The theorem gives mean-square concentration of normalized labelled counts when every nonempty subgraph has fewer than twice as many edges as vertices. It also gives a Poisson limit for strictly balanced patterns of density two.
* **Theorem 2, pp. 2 and 9–10.** Taking a single edge in Theorem 1 gives the mean-square limit $F/n^{3/2} \to 1/(2\sqrt{2})$ for the final edge count. This implies the requested expectation and high-probability bound. Now sample a fixed number of distinct vertices after seeing the graph. Their pairwise codegrees have an asymptotically independent Poisson law of mean 1/2. The proportions of pairs at distances two and three tend to 39.35% and 60.65% to the indicated precision. An operator norm bound controls all cuts between disjoint linear-sized sets simultaneously.
* **Proof.** Lemma 4, pp. 3–4, controls prescribed edges before the final stage. Lemma 6, pp. 6–8, conditions on that event and compares simultaneous survival queries for the entire pattern. The appendix gives a second counting argument for two-degenerate patterns.

## Lean 4 formalization

[`JSP960.terminal_results`](lean/JSP960.lean#L21-L62) addresses the edge-count and typical-structure questions for the same random process. It gives the expectation and upper tail, typical degrees, mean codegree, labelled and induced six-cycle counts, spectral and simultaneous cut estimates, a sublinear independence number, and concentration of almost all pair distances on two and three. The general fixed-pattern theorem, joint Poisson laws and exact proportions at the two distances are additional results of the paper.

See the [proof guide and build commands](lean/README.md), [source credits](lean/SOURCES.md) and [axiom audit](lean/verification.txt).

## Attribution

Xiru An ([@dawncx0825](https://github.com/dawncx0825)) directed the research and supplied the starting draft and research notes. OpenAI Codex developed the mathematical arguments, including the extension to arbitrary fixed triangle-free patterns, and prepared the revision and checks. No independent verification or priority decision is claimed.

The edge-count result was proved by [OpenAI, manuscript 188](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/188.md) and [Peter Keevash, Theorem 6.1](https://arxiv.org/abs/2610.20414). The manuscript builds on OpenAI's continuation analysis and [Joos and Kühn's early process estimates](https://arxiv.org/abs/2412.15039v2). The contribution submitted for review is the full solution via fixed-pattern survival, including the derivation of the known edge count and the structural theorems.

Xiru An directed the Lean formalization. OpenAI Codex developed and checked the local proofs in [JSP960](lean/JSP960) and integrated the [upstream OpenAI development](lean/OAI/Combinatorics/TriangleRemoval), including its sharp terminal edge theorem.

## Reproduction

Compile in `paper/` with `tectonic terminal-structure-revised.tex`. The checks below use Python 3.10+ and the standard library. Run from the repository root with assertions enabled.

```sh
python3 -B checks/check.py
python3 -B checks/metric_check.py
python3 -B checks/witness_check.py
```

The first two scripts share an exact state enumerator. They visit 5,261 reachable labelled states for orders 3 through 7, checking identities on all 466 terminal graphs. The third checks formal attachments, exposed triangle types and suffix subsets for five specified root graphs up to bounded depths, with a triangle as a negative control. See [recorded output](checks/results.txt). These finite tests cannot establish the asymptotic statements.
