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

public import Proof

/-!
# The two theorems checked against Challenge
-/

public section

namespace KnuthStableMarriage

/-- Knuth's lower bound for the expected number of proposals. -/
theorem minimum_proposals (n : ℕ) (hn : 1 ≤ n) (Q : Priorities n) :
    (n + 1 : ℝ) * (harmonic n : ℝ) - n ≤ expectedProposals Q := by
  exact KnuthDA.minimum_proposals n hn Q

/-- Equality holds exactly for acyclic priority profiles. -/
theorem minimum_equality_iff (n : ℕ) (hn : 1 ≤ n) (Q : Priorities n) :
    expectedProposals Q = (n + 1 : ℝ) * (harmonic n : ℝ) - n ↔ KnuthDA.Acyclic Q := by
  exact KnuthDA.minimum_equality_iff n hn Q

end KnuthStableMarriage
