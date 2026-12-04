# Destruction at a field path

A strict or conditional destruction at an arbitrary owned field path has
an exact checker-state transition when its pieces can end. Successful
expression cleanup leaves every other root’s visible variable record
unchanged, including when a mutable reference supplies the destruction
target. In ordinary functions each owned slot is a whole root. For a live
source variable, both cleanup from an elaborated expression and the
function’s entry destructions preserve that record (`sourceCleanup_keeps_root`,
`entryDrops_keeps`, #38).
