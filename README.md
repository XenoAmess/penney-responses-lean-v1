# Formal results on first hits in permutation Penney games

Jin Xu · [Preprint 1.0](https://doi.org/10.5281/zenodo.25657894) · [Statement and proof index](PROOFS.md)

This snapshot covers parts of the proofs. It does not establish the three
main theorems end to end. Some results postdate the initial Lean archive.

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

Still missing are the link from iid atomless samples to finite orders, general overlap classifications,
all uniform error estimates, the small-length certificates as a whole and
their integration into the main theorems. In particular the statements about
an abstract ordered field do not by themselves instantiate a race.

Run lake exe cache get, then lake build Challenge Solution. Challenge contains
only statements, placeholders and definitions. Solution contains the proofs.
The full mechanical preflight covers the comparator targets in the index.
It is separate from editorial review or permanent registration.

OpenAI Codex contributed to the research, writing and formalization.
The proof sources are under MIT.
