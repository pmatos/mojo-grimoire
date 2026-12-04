# Last-use copies

A reachable flow check of an ordinary owned variable’s explicit copy
establishes that its whole value is readable, even after field writes
have changed its held or touched paths. With a distinct owned-slot
order, the emitted copy checks at the same type. Its exact resulting
state ends the last-use slots selected for that copy
(`RootCleanup.accepted_copy_rechecks`, #38). More generally, explicitly
ending distinct readable owned roots in order changes just their visible
bindings. A statement discarding a copy performs the final release
exactly once inside its expression. Its complete single-statement block
checks directly (`RootCleanup.checked_discard_copy`). For any sequence
of such copies, including repeated uses of different variables,
`CopySequence.checked` proves that the actual transformed block also
passes the reachable flow phase and preserves every live-after binding.
