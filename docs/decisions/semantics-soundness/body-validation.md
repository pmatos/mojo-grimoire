# From valid bodies to a valid program

The global type pass carries the exact ordered missing-return list if valid
bodies keep their missing returns. The global flow and folded passes each
carry acceptance from valid bodies. These statements quantify only over
actual source declarations, including destructors with fieldwise receiver
lifetimes. Combined with the two independently proved mode-selection
equalities and instantiation invariance, they reduce direct acceptance of
the entire explicit program to preserving its selected body validations
(`ValidationPreservation.checkElaborated_of_bodies`, #38). Preservation
of arbitrary individual bodies is not proved: the human ruled on 2026-12-07 that the general case is tested, not proved (ADR-2026-12-07-0953).
