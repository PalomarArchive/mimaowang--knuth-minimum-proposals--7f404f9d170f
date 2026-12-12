# The minimum expected number of proposals in stable marriage

**Han Wu** · [Mathematical proof](PROOF.md) · [Lean theorems](Solution.lean) · [Verification](#check-the-proof-in-lean)

**A common priority order minimizes the expected number of applications in student-proposing deferred acceptance.** We prove [Knuth’s conjecture](https://arxiv.org/pdf/math/9503235#page=8) for every market size when students rank schools independently and uniformly at random. Schools can sometimes disagree about whom to admit and still attain the minimum. We give an exact test for when this happens.

There are $n$ students and $n$ schools, each with one seat. Every school fixes a strict ranking of all students before the students draw their lists. Under student-proposing deferred acceptance, a student applies first to the school at the top of the list and moves down the list after each rejection. A school holds the highest-priority applicant it has seen so far. A student admitted to a third choice has therefore made three applications. Counting applications gives the sum of the students’ assigned ranks.

For every positive integer $n$ and every profile $Q$ of school priorities, the expected total number of applications satisfies

$$
T(Q) \ge (n+1)H_n-n, \qquad H_n=\sum_{k=1}^n \frac{1}{k}.
$$

**The inequality is strict exactly when one school ranks three students in the order $a,b,c$ and another ranks $c$ above $a$.** The three students need not be consecutive on the first list. The absence of this pattern is [Ergin’s acyclicity condition](https://doi.org/10.1111/j.1468-0262.2002.00447.x) for schools with one seat.

For example, three schools can use any mixture of $a>b>c$ and $b>a>c$ and still attain the minimum of $13/3$ applications on average. But if one school uses $a>b>c$ and another uses $c>a>b$, the average exceeds $13/3$ whatever the third school does.

## What was known

[Knuth (1996, §6)](https://doi.org/10.1006/jagm.1996.0020) found the value for a common priority order. [Knoblauch (2007, Proposition 3)](https://media.economics.uconn.edu/working/2007-15.pdf#page=5) showed that for any sequence of priority profiles the ratio of the expected number of applications to Knuth’s value tends to one as the market grows. The ratio could approach one from either side. Knuth’s question asks whether it can ever fall below one, even in a single finite market.

For acyclic priorities, equality follows by [combining results of Ergin and Bade](REFERENCES.md#priorities-and-assignment). Our main step is to prove that **every priority profile containing a cycle has an expected total strictly above the minimum**. This resolves [`KnuthStableMarriage.minimum_proposals` in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/a370ac7b70407eff0cef2472ba36997aeba5a45f/FormalConjectures/Paper/KnuthStableMarriage.lean#L65-L73) and completes the characterization of equality. Knuth’s two questions about the maximum are separate.

## How the proof works

Imagine inserting one extra school at a uniformly random position on each student’s list, independently across students. The extra school rejects everyone, so the original assignments stay the same. Give the outcome one point if anyone applies to the extra school. Then subtract one point for each student who applies there and is the sole applicant to the real school that eventually admits them.

This score measures the gap from Knuth’s bound. Its expectation is exactly the gap divided by $n+1$. Some outcomes score below zero. For example, if exactly two students apply to the extra school and each is the only applicant to their final school, the score is $-1$.

The [proof](PROOF.md) groups outcomes that carry the same probability and counts their contributions together. The difficulty is that two chains of rejections can pass through the same student. We count the students reached by either chain just once, then hold the shared parts fixed while varying the rest of the assignment. The remaining choices form directed forests. A determinant counts these forests with signs. Regrouping its terms across assignments shows that the contributions in each group sum to at least zero. A priority cycle always leaves a strictly positive contribution.

[References and attribution](REFERENCES.md) give the sources for the matching and counting arguments.

## Check the proof in Lean

The project uses Lean 4.36.0 and the Mathlib revision in [`lake-manifest.json`](lake-manifest.json). With [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

[`Challenge.lean`](Challenge.lean) gives the definitions and the two statements. Each statement has an intentional `sorry`, so building this file produces two warnings. [`Solution.lean`](Solution.lean) imports [`Proof.lean`](Proof.lean) and proves both statements independently of `Challenge`. To build just the proof, run `lake build Solution`.

[`Check.lean`](Check.lean) prints both types and fails if either proof depends on any axiom outside `propext`, `Classical.choice` and `Quot.sound`. On Linux with Bubblewrap and user namespaces available, run the statement comparison as well.

```sh
lake comparator
```

[`comparator.json`](comparator.json) names both theorems, permits those three axioms and requests Nanoda as an additional checker. The [proof guide](PROOF.md#where-to-look-in-lean) maps the main steps to Lean declarations. The [source notes](NOTICE) identify the definitions taken from Formal Conjectures.

## Authorship and use of AI

I worked with OpenAI Codex to develop the mathematical proof and formalize it in Lean. I also used Codex to examine small examples, run the verification checks and prepare the written proof. [`formalization.yaml`](formalization.yaml) gives further details.

To cite this work, use [Han Wu, *The minimum expected number of proposals in stable marriage* (2026)](CITATION.cff). The proof and documentation are available under the [Apache License, Version 2.0](LICENSE).
