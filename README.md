# Helly capacity of finite relations

John Tripodo · Lean 4.36.0 · Apache-2.0

How many columns can a cover have if deleting any one leaves a row uncovered?
In the Nth tensor power, incidence must hold in every coordinate. Write h(N)
for the largest size of such a minimal cover. Removing duplicate rows and
retaining only inclusion-minimal neighbourhoods preserves every cover.
The main theorem identifies the limit of h(N)^(1/N) with two rates on
this reduced relation.

## Reproduce

    lake exe cache get
    lake build Solution

Mathlib is pinned in lake-manifest.json. Challenge.lean states the three
targets independently with deliberate proof holes. Build Solution separately.
It prints the axiom dependencies of all three targets. The allowed set is
propext, Classical.choice and Quot.sound.

## What Comparator checks

* **HellyCapacity.clutter_equivalence** proves equality of the three rates
  and convergence of the root sequences, for nonempty finite row types
  with no empty row. Any representative set satisfying IsRowClutterRep
  works. The two comparison counts are the largest induced matching
  and the largest lower-triangular support with nonzero diagonal.
* **HellyCapacity.lemma_1_1** bounds the largest minimal cover below by
  M! divided by the product of the label factorials for any triangular
  template in a row clutter with prescribed counts summing to M.
* **HellyCapacity.theorem_1_quantitative** turns a size k template at
  power L into both a balanced multinomial bound and its polynomial-loss
  estimate at lengths Lkm+r, directly on a reduced relation.

Equal label counts make the template witnesses private, a standard
type-class argument. The contribution is the completion step. A row
outside the designated witnesses uses some template row too few times.
At every other position, choose a column avoiding that template row.
This covers the new row while missing every designated witness.
Pruning then preserves all the prescribed columns.

## Further results

The package also builds the arbitrary-field fitting-rank bound, the
rook and Shrikhande metric-ball separation and the cubelike and dihedral
capacity examples. These are outside the three Comparator targets.
The manuscript supplies separate exhaustive checks for the remaining
one-copy bounds. No general equality of the finite counts is claimed.

The work builds on the type-class argument of Christandl, Vrana and
Zuiddam and Chee, Le and Ta. See formalization.yaml for references.
AI systems contributed substantially to the mathematics, drafting and
Lean proofs under John Tripodo's direction. No human proof verification
or priority claim is made.
