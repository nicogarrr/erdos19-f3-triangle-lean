# Erdős #19: 15-colouring the F3 triangle for T ≤ 6

The Lean theorem `EFLF3.f3_triangle_low` proves that every line of an
order-15 F3 triangle can be properly coloured using a palette of fifteen
colours when `T ≤ 6`, where `T` counts triples meeting all three private
point groups. The model has exactly three quintets, no longer lines, and
three distinct pairwise intersections of quintets. Points are labelled
`Fin 15`; labels add no incidence condition. The cases `7 ≤ T ≤ 9` have
only a partial colouring in this project. The complete F3 triangle and
Erdős Problem 19 are not claimed.

## Build

Use Elan or the pinned Lean 4.37.1 directly. Mathlib and its dependencies are
pinned in `lake-manifest.json`.

```sh
lake exe cache get
lake --wfail build
```

- `EFLF3/Model.lean` defines the space, triangle, colouring predicate and counts
  `Triangle.T` (private triples) and `Triangle.e` (exterior triples and quadruples).
- `EFLF3/Geometry.lean` proves the private groups and exterior group each have
  three points, and proves `Triangle.T_le_nine` and `Triangle.no_T_ge_ten`.
- `EFLF3/Incidence.lean` proves that distinct lines intersect in at most one
  point and that every nonanchor long line is a private triple or exterior.
- `EFLF3.lean` re-exports the audited interface and geometry lemmas.

## Integrated partial proof lanes

- `EFLF3/ViaA/` contains the exterior preparation and partial Pasch proof for
  the low-`T` manuscript route. Its public declarations use the same model as
  the rest of the project.
- `EFLF3/Dense*.lean` proves a common 12-colour partial colouring for
  `7 ≤ T ≤ 9`: the core-touching exterior lines and all private triples.
  The interior pairs, the anchors, and purely exterior lines are not included.
  Ordinary exterior preparation also allows any `T` and can preserve a reserve.
- `EFLF3/ViaB*.lean` contains the finite low-`T` route, row completion,
  block colouring, peel soundness, the staged coefficient evaluator, and
  transfer of the private-triple list theorem back to the geometric model.
  Real interior pairs now map to the residual certificate with exact weights
  and an anchor matching can be chosen before the lists for `1 ≤ T ≤ 6`.
  `Triangle.viaB_nonempty_cut` proves the full colouring in that interval;
  its low-`T` family census is now checked by the Lean kernel.
  `Triangle.viaB_empty_cut` also proves the full colouring for `T = 0` by
  a kernel-checked coefficient and its 6-list-colouring transfer.
- The complete 15-colour theorem for all `T` is not yet present.
  The routes compile together; later versions must still close the open
  colouring steps and supply the universal theorem.

The proof modules have no `sorry` proofs, no `native_decide` calls,
and no declared axioms. Both low-`T` cuts and the dense partial colouring
use only the standard Lean axioms from the Comparator whitelist. See
`checks/partial-axioms.txt` for the transitive audit.

## Challenge and verification

Run from the repository root using the pinned toolchain:

```sh
python3 scripts/check-palomar-sources.py --submission
lake --wfail build Solution
lake build Challenge
lake comparator
```

`comparator.json` selects `EFLF3.f3_triangle_low`. `Challenge.lean` duplicates
only the definitions needed from the model and leaves one intentional theorem
hole, as required by Palomar. It is excluded from the default strict build.
`Solution.lean` proves the advertised theorem by combining
`Triangle.viaB_empty_cut` and `Triangle.viaB_nonempty_cut`. The solution uses
only `propext`, `Classical.choice`, and `Quot.sound`.

The local source checks and Comparator are separate from the registry's
official preflight on the submitted Git commit. The Lake project is at the
repository root. This formalization is licensed Apache-2.0.

The mathematical source is the [pinned low-triple proof audit](https://raw.githubusercontent.com/nicogarrr/erdos-19-efl-n15/40cc4556dffb614424bf3be5d169d00de42425f2/appendices/n15-f3-triangle-interior-39/f3-T0-through-T6-proof-audit.md).
The separate written proof and verifiers are not imported as axioms and keep
their original license.
