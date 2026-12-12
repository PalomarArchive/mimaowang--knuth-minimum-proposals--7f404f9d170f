/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Han Wu.

The preference and algorithm definitions are adapted from Formal Conjectures.
See NOTICE for the exact source files and changes.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.FinRange
public import Mathlib.Logic.Function.Iterate
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Knuth's minimum proposal conjecture

Each side has n agents. Each permutation sends a candidate to a zero-based rank.
The proposer goes down the list in order, with a proposal to the first choice
counting as one. The receivers have arbitrary fixed rankings Q. We average over
every profile of proposer rankings with equal weight.

The first theorem is the question in Section 6 of Knuth (1996), as stated in
Formal Conjectures. The second characterizes equality. This file contains the
two intentional challenge holes. Solution proves both without importing Challenge.
-/

@[expose] public section

namespace StableMarriage

/-- Complete strict rankings on both sides of a market of size `n`.
Each permutation sends a candidate to a rank, with smaller ranks preferred. -/
structure Profile (n : ℕ) where
  /-- The rank that each man assigns to each woman. -/
  manRank : Fin n → Equiv.Perm (Fin n)
  /-- The rank that each woman assigns to each man. -/
  womanRank : Fin n → Equiv.Perm (Fin n)
  deriving Inhabited

/-- The number of proposals made by each applicant and the tentative holder
of each school seat after a sequence of proposals. -/
structure ProposalState (n : ℕ) where
  /-- Number of proposals already made by each man. -/
  next : Fin n → ℕ
  /-- Man whose proposal each woman currently holds. -/
  held : Fin n → Option (Fin n)

/-- One proposal, or no change if every man is matched or has exhausted his list. -/
def proposalStep {n : ℕ} (p : Profile n) (s : ProposalState n) : ProposalState n :=
  match (List.finRange n).find? (fun m ↦ s.next m < n ∧ ∀ w, s.held w ≠ some m) with
  | none => s
  | some m =>
    if h : s.next m < n then
      let w := (p.manRank m).symm ⟨s.next m, h⟩
      let accept := match s.held w with
        | none => true
        | some old => decide (p.womanRank w m < p.womanRank w old)
      ⟨Function.update s.next m (s.next m + 1),
        if accept then Function.update s.held w (some m) else s.held⟩
    else s

/-- The terminal state of men-proposing deferred acceptance, after $n^2$ possible proposals. -/
def deferredAcceptance {n : ℕ} (p : Profile n) : ProposalState n :=
  (proposalStep p)^[n * n] ⟨fun _ ↦ 0, fun _ ↦ none⟩

/-- The total number of proposals in men-proposing deferred acceptance. -/
def numProposals {n : ℕ} (p : Profile n) : ℕ :=
  ∑ m, (deferredAcceptance p).next m

end StableMarriage

namespace KnuthStableMarriage

/-- A fixed profile of women's rankings of men. -/
abbrev Priorities (n : ℕ) := Fin n → Equiv.Perm (Fin n)

/-- Expected number of proposals, averaging over the independent uniform rankings of all men. -/
noncomputable def expectedProposals {n : ℕ} (Q : Priorities n) : ℝ :=
  (∑ P : Priorities n, (StableMarriage.numProposals ⟨P, Q⟩ : ℝ)) /
    Fintype.card (Priorities n)

end KnuthStableMarriage

namespace KnuthDA

/-- At unit capacity, Ergin acyclicity prohibits reversing the endpoints of any
strict three-person ranking at another receiver. -/
def Acyclic {n : ℕ} (Q : KnuthStableMarriage.Priorities n) : Prop :=
  ∀ w v i j k, Q w i < Q w j → Q w j < Q w k → Q v i < Q v k

end KnuthDA

namespace KnuthStableMarriage

/-- Knuth's lower bound for the expected number of proposals. -/
theorem minimum_proposals (n : ℕ) (hn : 1 ≤ n) (Q : Priorities n) :
    (n + 1 : ℝ) * (harmonic n : ℝ) - n ≤ expectedProposals Q := by
  sorry

/-- Equality holds exactly for acyclic priority profiles. -/
theorem minimum_equality_iff (n : ℕ) (hn : 1 ≤ n) (Q : Priorities n) :
    expectedProposals Q = (n + 1 : ℝ) * (harmonic n : ℝ) - n ↔ KnuthDA.Acyclic Q := by
  sorry

end KnuthStableMarriage
