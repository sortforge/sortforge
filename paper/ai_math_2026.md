# What the 2026 AI mathematics literature suggests for SortForge

*Research survey, 12 December 2026*

The strongest transferable idea was to prove how much room a proposed argument has left. That changed the order of work here. We tested the normalization of the 1995 butterfly potential, found an exact counterexample, and then bounded the optimum of the underlying experiment independently of the failed formula.

[Research note and proofs](butterfly_price.pdf) · [Lean counterexample](../proofs/ButterflyResidual.lean) · [Rational certificate](anc/butterfly_price.py) · [Experiment](../experimental/scripts/prefix_mismatch.py)

## Scope and evidence

Neon A2 surveyed three collections and an adjacent set of papers. The collection counts describe the search space. Full-text reading was selective. Papers and proof bundles overlap across collections, and the registry covers human work too. A formal proof checks its specified statement. It does not by itself establish priority, authorship, practical performance or equivalence to a paper's informal interpretation.

| Collection | Coverage in the December snapshot | Selected full-text work |
|---|---|---|
| [Palomar](https://palomar-registry.org/) · [machine interface](https://palomar-registry.org/llms.txt) | 2,628 results from 1,956 projects | Seven external cases spanning eight records. Source proofs and, where available, accompanying manuscripts. |
| [OpenAI math](https://github.com/openai/math) · [Ten Proofs](https://github.com/openai/ten-proofs) | 748 manuscripts in 379 families in the main catalog | Eight texts across seven cases, counting two selected chapters as separate texts. Companions and formal libraries were sampled. |
| [Anthropic formal-math](https://github.com/anthropics/formal-math) and related papers | Six projects in the central repository | Five project papers and Knuth's account of Claude's cycles. The lattice collection was surveyed at abstract level. |
| Adjacent 2026 papers | 18 items mapped | Selected complete TeX manuscripts plus targeted sections of longer verification studies. |

The primary sources below carry the mathematical claims. The proposed uses in SortForge are our deductions. In particular, OpenAI describes its collection as research data of mixed verification status. The [revision history](https://github.com/openai/math/blob/main/history.md) matters when relying on a statement.

## 1. Price the local obstruction

**A hypothesis can be false at precisely the scale where it looks most persuasive.** The relevant comparison is between a proposed potential and a realizable process forcing nearly the same cost.

* [Tomar, lead-pattern potentials, Theorems 7.1 and 7.3](https://github.com/tejasvi/merging-networks-theorems-7-1-7-3-lean) and [Theorem 7.2 and Remark 7.9](https://github.com/tejasvi/merging-networks-theorem-7-2-remark-7-9-lean). The second development includes a barrier proof for a class of prices. A certificate of what that class cannot prove is as valuable as a feasible price. The distinction here is between disproving one proposed formula and showing every binary method is close to its ceiling.
* [OpenAI, sharp binary-information contraction, §§1.2–1.3, 3, 5–7](https://raw.githubusercontent.com/openai/math/main/preprints/Sharp-binary-information-contraction-on-the-discrete-cube-September-24-2026/main.pdf). Splitting the cube gives an exact joining cost. Retaining the conditional mean repairs a scalar induction. A priced optimization isolates an interior pair and common-output corners. Our analogous move is to keep the residual variance at each bias and separate the local gate inequality from its normalization.
* [Alpöge and Furman, §7.2 and Appendix B](https://arxiv.org/abs/2608.13637) and [the zeta23 formalization](https://github.com/anthropics/formal-math/tree/main/zeta23). The finite periodic optimization and negative controls motivate testing the bound on objects that saturate the method. Here the equal-input diagonal yields the simplest possible falsifier.
* [Dupont et al., optimizing the matrix multiplication exponent](https://arxiv.org/abs/2608.16884). The numerical maximizer and a dual inequality have different jobs. The SortForge polygon iteration can be replaced without affecting the proof, because the checker verifies the final inequalities directly.
* [OpenAI, Ten Advances, chapters 9–10](https://cdn.openai.com/pdf/ten-proofs-oai.pdf). Strengthened invariants survive recursive composition. In the compactness counterexamples, a local discrepancy becomes a difference of potentials. We retained a squared mismatch term when summing over gates instead of discarding slack.

**Result of applying this line of thought.** For [Kahalé et al., Definition 3.1 and Conjecture 1](https://research.engineering.nyu.edu/~suel/papers/size.pdf), the finite formula fails at depth 18. The infinite butterfly spends within ten billionths of the optimal expected cost per wire under independent binary inputs and vanishing mean output uncertainty. Equality is open. The next place to look for an improvement is the wiring constraint shared by many random restrictions of the same network.

## 2. Measure dependence across restrictions

* [OpenAI, Thorp shuffle, Lemmas 3.1–3.2 and Proposition 6.1](https://raw.githubusercontent.com/openai/math/main/preprints/Optimal-order-mixing-of-the-Thorp-shuffle-September-26-2026/paper.pdf). A single card can look uniform long before the deck does. The paper conditions on exposed trajectories and then combines complementary blocks. For sorting, two copies with the same high digits and independent next bits measure a conditional squared bias gap exactly in expectation. This use only needs conditional independence. We have no reduction from a random switch to a comparator.
* [Farnamfar, Katz–Tao sum–difference exponent](https://arxiv.org/abs/2611.19594) and [Wong et al., Shannon inequalities](https://arxiv.org/abs/2606.05729). Conditional copies preserve more constraints than marginal entropies. For three or four labels, use a small collection of copies with shared prefixes, then screen candidate inequalities on low-dimensional projections before expensive certification.
* [Graph thresholds](https://raw.githubusercontent.com/openai/math/main/preprints/A-Sharp-Threshold-Bound-for-Monotone-Graph-Properties-September-25-2026/paper.pdf) and [hypergraph influences](https://raw.githubusercontent.com/openai/math/main/preprints/A-uniform-influence-bound-for-hypergraph-properties-October-5-2026/hypergraph-influences.pdf). Their restrictions preserve the symmetries needed later in the proof. A generic intermediate wire lacks graph relabeling symmetry. The usable lesson is to preserve one shared random restriction across the competing wires.
* [Claude, VP versus VNP, Figure 1 and Appendices A and E](https://github.com/anthropics/formal-math/blob/main/vp-vnp/paper.pdf) and [Claude, 3-SAT, §4 and Appendix B](https://github.com/anthropics/formal-math/blob/main/eth/paper.pdf). The former separates two structural regimes, the latter accounts for simultaneous row and column decompositions. A plausible sorting dichotomy is that many comparisons have mismatched biases, or near-matched comparisons force enough repeated dependencies to waste gates elsewhere. Algebraic circuit lower bounds do not directly apply to Boolean min and max.
* [Low-degree sensitivity](https://data.palomar-registry.org/entries/PALOMAR-2026-11-26-000003-v1.json), [entropy quotients](https://data.palomar-registry.org/entries/PALOMAR-2026-11-24-000005-v1.json), [zero-error capacity](https://data.palomar-registry.org/entries/PALOMAR-2026-12-04-000017-v1.json), [depth-three circuits](https://raw.githubusercontent.com/openai/math/main/preprints/Beyond-the-Square-Root-Exponent-for-Depth-Three-Boolean-Circuits-September-23-2026/main.pdf) and [shifted matching matrices](https://raw.githubusercontent.com/openai/math/main/preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026/shifted-matching-psd.pdf) are useful controls. Each requires a structural hypothesis beyond a small number of marginals. None alone justifies assuming all legal wire couplings are independent.

## 3. Search for a repeatable construction

* [Alman and Vassilevska Williams on 3SUM and APSP](https://arxiv.org/abs/2610.06783), Lemma 37 and Corollary 38, sort lists into blocks. They handle pairs in different blocks by thin matrix multiplication and scan pairs inside a block directly. For ttsort, the analogous question is which cross-block comparisons a summary of the block boundaries can rule out for every valid input. The summary must be known at schedule construction time to eliminate a comparator in a fixed network.
* [Knuth, Claude's Cycles](https://cs.stanford.edu/~knuth/papers/claude-cycles.pdf) uses a small residue description valid for a whole family. [Xia et al. on combinatorial design](https://arxiv.org/abs/2603.08322) use structural bounds and search together. For periodic merging, expose the dependence on residues, prove the schedule respects each wire, and check boundaries independently.
* [Crmarić, Kovač and Rupčić on autoconvolution](https://arxiv.org/abs/2611.12685) give a construction that escapes a numerical plateau. [ImprovEvolve](https://arxiv.org/abs/2602.10233) separates improving a candidate from perturbing it. [Ramsey graph generation](https://arxiv.org/abs/2603.09172) evaluates prospects for completion. An analogous search should score a comparator prefix by information gain and eventual repair cost separately. A poor small sorter could still be a useful repeatable component.
* [Claude on invariant subspaces](https://github.com/anthropics/formal-math/blob/main/isp-hilbert-spaces/paper.pdf) is a useful distant comparison for assembling a global obstruction from finite stages. No operator-theoretic implication for comparator networks is claimed.

## 4. Make a tiny witness independently checkable

[Tomar on selecting three or four items](https://data.palomar-registry.org/entries/PALOMAR-2026-12-03-000084-v1.json), [Tanaka on the hypercube](https://data.palomar-registry.org/entries/PALOMAR-2026-12-03-000065-v1.json), [Canli on Gallai–van der Waerden numbers](https://data.palomar-registry.org/entries/PALOMAR-2026-11-13-000005-v1.json) and [Kejriwal on Ramsey numbers](https://arxiv.org/abs/2612.04412) show several ways of turning large searches into finite verification tasks. For this counterexample we needed just two natural-number recursions, with their rounding error bounded symbolically. The separate large polygon computation still relies on Python and the written proof of the verifier.

## Follow-up checks

Neon reread the passages clipped in the first extraction of the 3SUM and VP versus VNP papers, including the block-sorting argument above and Appendix N of [VP versus VNP](https://github.com/anthropics/formal-math/blob/main/vp-vnp/paper.pdf). The latter separates approximation errors at successive recursion scales before extracting the constant coefficient. Remark N.6, the consequence for determinantal complexity, is explicitly outside that paper's formalization.

The independent review of the [polygon checker](anc/butterfly_price.py) raised one question about normalization. The raw polygon earns a squared-gap coefficient of one half. Dividing by the loss factor gives exactly 1 / (2 × (1 + η)), as used on page 2 of the research note. The checker verifies that this exceeds the stated 0.499999. The large certificate still relies on Python and the written argument.

## Unresolved

The reason to pursue the mismatch inequality is its global consequence. A bound of 0.009 times the number of wires times log base two of the width, up to a linear loss, would improve the existing exact-sorting constant. The archived recursive mergers pay far more, but they are a biased sample. No universal estimate of that strength follows from the experiments. The earlier 1.79435 information-capacity target still needs both a correlation argument and a proof that equal-label gates do not change the asymptotic price.

The survey did not recompile the external proof libraries or audit every result family. It covered the main Thorp paper, selected proof modules, and targeted chapters of Ten Advances. The four lattice manuscripts, Fermat library and large flag-algebra appendices received only partial coverage. Papers available in full were prioritized over announcement posts. No claim of independent priority follows from this scan.
