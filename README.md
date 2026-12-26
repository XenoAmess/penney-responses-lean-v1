# Formal results on first hits in permutation Penney games

Jin Xu · [Preprint 1.0](https://doi.org/10.5281/zenodo.25657894) · [Statement and proof index](PROOFS.md)

This snapshot covers parts of the proofs. It does not establish the three
main theorems end to end. Some results postdate the initial Lean archive.

* IID, RankLaw and Race use any real probability measure with zero
  singleton masses. The joint law of every initial segment of the process
  is the corresponding finite product measure. All orders have probability
  1/n!, and comparisons of their ranks agree with those of the observations
  almost surely. The direct window event and the counted event agree at
  every offset. The race terminates almost surely, the sum gives its win
  probability, and the necessity direction of Theorem 3 holds for that process.
* Finite and FirstHit count global orders. For every length the first
  window has one winning order per label. The difference at the next time
  is the signed one-step load. Strict superiority at every later time
  requires positive load and excludes the four ties. These results use
  one-based ranks and zero-based offsets.
* Propagation proves the persistence of a positive total from nonnegative
  prefix weights using zero-based global ranks.
* Shift proves the complete one-step overlap formula. Positive overlaps
  are precisely the insertions. Rotation is the unique double overlap.
  The shift-one load advantage and the first strict inequality for rotation
  hold for all lengths at least three.
* Overlap reconstructs the shared global ranks at arbitrary shifts.
  Encoding the exclusive ranks as subsets proves the central binomial and
  half bounds. Short.lemma_five proves the three conclusions of Lemma 5
  without using the exact product over the gaps.
* Loss and Point prove the pointwise inequality by disjoint counting
  and a union bound. Tail sums the uniform geometric error. LargeTime
  proves the fixed-time criterion, strict rotation advantage and overall
  sign assertion of Theorem 3 for every k at least eight on the iid process.
* Seven proves that two distinct shifts cannot both have counts above half
  the central binomial bound for the same ordered pair of patterns. This
  gives all three conclusions of Theorem 3 down to length seven, including
  all offsets, without enumerating the pairs at length seven.
* Pivot restricts the available ranks on one side of a shared value.
  SixShape shows that a large shift-two contribution forces a monotone
  opening at length six. Six proves the full time criterion, rotation
  corollary and total signs from length six onwards, with no case table.
* Prefix, Branch and Signed identify zero-based prefix paths with actual
  one-based first-winner orders at every length and offset. Grouped proves
  that consolidating equal prefix weights preserves all future totals.
  Horizon and Three verify the four length-three representatives in the
  kernel. Process proves Theorem 3 at length three and at all lengths
  at least six. Lengths four and five are still incomplete.
* Blocks and TimeLaw prove independence for two standardized blocks of
  uniform finite orders, the first-hit decomposition, and both survival
  estimates, using Survival for the prefix ratio.
* Totals sums the finite-order laws, proves that all winning masses
  sum to one, and derives the normalized comparison between two races.
* Duration identifies the survival sum with the finite first moment of
  the stopping law. Complement gives a bijection of winning orders under
  simultaneous value complementation, at every time and for the totals.

  The remaining comparisons have additional hypotheses.
  Comparison and Opening prove inequalities on normalized weights and
  extremum selection under explicit hypotheses.

* Step and Families establish Lemma 4, including length three and both
  value complements. A one-step overlap with no coinciding ranks forces
  unit increments in one of the two directions. For a rotation, matching
  successive positions gives M and matching alternate positions gives E
  at odd lengths only.

Still missing are the exact gap product,
the truncation error estimates, the small-length certificates as a whole and
their integration into the main theorems. In particular the statements about
an abstract ordered field do not by themselves instantiate a race.

Run lake exe cache get, then lake build Challenge Solution. Challenge contains
only statements, placeholders and definitions. Solution contains the proofs.
The full mechanical preflight covers the comparator targets in the index.
It is separate from editorial review or permanent registration.

OpenAI Codex contributed to the research, writing and formalization.
The proof sources are under MIT.
