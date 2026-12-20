# Sources and modifications

The files under `OAI/Combinatorics/TriangleRemoval/` are the complete source subtree from [openai/math, 25d68c07](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Combinatorics/TriangleRemoval). The Git tree object is `2e9aa2b8d055f1e165f77d946846abad6db86d28`. The 287 source files are unchanged. See [OpenAI's license](LICENSE-OpenAI) and [problem 188](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/188.md). Only the proof source is imported. The comparator challenge statement is not used.

The JSP960 development was prepared with OpenAI Codex under Xiru An's direction. It uses the upstream graph representation, probability laws, prefix tracking, independent recursion, exposure queries, witness encoding and sharp terminal edge theorem. The edge-count result is due to OpenAI and was also obtained by [Peter Keevash](https://arxiv.org/abs/2610.20414). The Lean dependency here is OpenAI's proof.

The following adaptations of the upstream Apache-2.0 source are distributed under that license. All paths on the right are relative to the source subtree above.

| Module in JSP960 | Upstream proofs adapted and main changes |
| --- | --- |
| ForestSeed | Process/{EdgeMatching,RootSet,Attachment,MatchingSeedEdgeRoots,MatchingSeedFullEdge,FreshMemSelected}, Embeddings/{TriangleGrowth2,EmbeddedWitnessRoots}, Queries/{KeyCandidate,CallPathCollisionWitness,VertexCall}. Order forest roots with at most one earlier neighbour. For a star place its centre first. |
| WideWitness | Process/{ValidIndexedAttachments,IndexedWitnessCode,IndexedAttachmentOlder,WitnessDimensions}, Embeddings/EmbeddedWitnessPathSize, Queries/MarkedIndexedAttachmentPattern. Enlarge the witness code to allow up to three initial edges on four vertices. |
| ForestCount | Coupling/InitialAssignmentSetBound, Process/{BackEdgesCardSplit,WitnessCountEventually}, Embeddings/WitnessEmbeddingBound. Separate the vertex count from the edge count and replace the matching mass by a forest bound. |
| ForestCollision | Tracking/RootedCountedTracedRepeat and Queries/CanonicalCollisionSum. Carry the new seed and its two independent counts through the collision cover. |
| ForestWeight | Process/{IndexedWitnessCodeCard,WitnessDimensionEquiv,CardBiUnion}, Asymptotics/{EndpointMarksExponential,OneAddLogRpow} and Stability/ContinuousCavityWeightClip. Sum over abstract nonnegative root mass and keep the enlarged collision budget. |
| ForkCost | Process/CardBiUnion and Stability/GridCavityWeightLower. Use three root vertices, two incident edges and separation in the prefix. |
| MaskMoments, MaskConcentration | Tracking/{GoodPrefixSurvivalMoments,PrefixDTendstoTop} and Process/AveragedSingletonSurvivalError. Restrict both sampled edges by an arbitrary prefix-dependent mask. |

The remaining modules derive the statements in the main file and the auxiliary conditional estimates. The local proof of degree concentration uses an averaged estimate over the entire family of incident edge pairs. It does not assume an asymptotic survival formula for every prescribed pattern.

The compact verifier creates a temporary compilation unit by concatenating all transitive Lean sources of the upstream Main in dependency order. It replaces their import headers with one Mathlib import and adds module boundary comments. It checks a pinned SHA-256 before compiling. By default each local module is then compiled separately. With `--compact`, local modules and the audit form a second compilation unit in topological order, each body enclosed by a separate section. Both modes use freshly generated files and check the complete list of printed axiom sets. The source files in this directory retain their normal imports for modular Lake builds.
