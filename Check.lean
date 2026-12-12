module

import Solution
import Lean.Util.CollectAxioms

/- Run with `lake env lean Check.lean`. This file imports the solution only. -/

#check KnuthStableMarriage.minimum_proposals
#check KnuthStableMarriage.minimum_equality_iff
#print axioms KnuthStableMarriage.minimum_proposals
#print axioms KnuthStableMarriage.minimum_equality_iff

run_cmd do
  for name in [``KnuthStableMarriage.minimum_proposals, ``KnuthStableMarriage.minimum_equality_iff] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
