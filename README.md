# The minimum expected number of proposals in stable marriage

**Han Wu**

This repository proves [Knuth's minimum conjecture](https://arxiv.org/pdf/math/9503235#page=8) and characterizes every priority profile that attains the minimum. There are $n$ applicants and $n$ schools, each with one seat. Each applicant draws a complete ranking of the schools independently and uniformly. Each school has a fixed strict ranking of all applicants. The schools may disagree arbitrarily.

Let $T(Q)$ be the expected number of proposals in applicant-proposing deferred acceptance when the schools use priorities $Q$. For every positive integer $n$ and every $Q$,

$$
T(Q) \ge (n+1)H_n-n, \qquad H_n=\sum_{k=1}^n \frac{1}{k}.
$$

**Equality holds exactly when the priorities are acyclic in the sense of [Ergin (2002)](https://kylewoodward.com/blog-data/pdfs/references/ergin-econometrica-2002A.pdf).** The test is simple. If one school ranks three applicants in the order $a,b,c$ and another ranks $c$ above $a$, the expected number of proposals is strictly larger. The three positions at the first school need not be consecutive. In the absence of such a pair of schools, the bound is attained.

For example, with three applicants the schools can use any mixture of $a>b>c$ and $b>a>c$ and still attain the minimum of $13/3$. A school with $a>b>c$ and one with $c>a>b$ already force a strict increase, whatever the third school does.

## What the bound adds

[Knuth (1996, §6)](https://doi.org/10.1006/jagm.1996.0020) computed the value for a common priority order and asked whether disagreement could ever lower it. [Knoblauch (2007, Proposition 3)](https://media.economics.uconn.edu/working/2007-15.pdf#page=5) showed that the expected rank sum is asymptotic to $n\log n$ for arbitrary sequences of priorities. That limit leaves open the sign of the difference at any finite market size.

For acyclic priorities, [earlier results on assignment rules](REFERENCES.md#priorities-and-assignment) already imply equality. The key case is a priority profile with a cycle. We prove that every such profile gives a strictly higher expected rank sum. Together the two cases settle the minimum question for every size.

The first theorem answers [`KnuthStableMarriage.minimum_proposals` in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/a370ac7b70407eff0cef2472ba36997aeba5a45f/FormalConjectures/Paper/KnuthStableMarriage.lean#L65-L73). The second theorem gives the equality criterion. Knuth's questions about the **maximum** and the uniqueness of its maximizers are separate.

## How the proof works

A school that sees just one applicant gives a way to measure the gap from the bound. Insert an extra school at an independent random position on each list and have it reject everyone. Let $S$ be the set of applicants who reach it. Let $D$ count those members of $S$ who are the sole applicants to their final schools. The gap divided by $n+1$ is exactly the expectation of $\mathbf{1}_{S\ne\varnothing}-D$.

An individual outcome can have a negative score. The [proof](PROOF.md) groups outcomes by the numbers of schools each applicant ranks above the final assignment. Within each group, paths of rejected proposals can meet. Taking unions of reachable sets counts their shared vertices once. Holding the intersections and their successors fixed leaves a signed sum over forests. A second count, using a pair of schools for each applicant, shows that this sum is nonnegative. A priority cycle supplies an outcome with a strictly positive contribution left over.

[References and attribution](REFERENCES.md) describe the earlier results on stable matching, priorities, envy and forest enumeration used in the argument.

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

## Authorship and license

Han Wu chose the research question and directed the investigation. OpenAI Codex developed the mathematical argument, wrote the Lean proofs and documentation, and ran the local checks. [`formalization.yaml`](formalization.yaml) describes the workflow and the scope of verification.

The repository is licensed under the [Apache License, Version 2.0](LICENSE).
