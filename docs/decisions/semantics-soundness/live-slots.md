# Cleanups keep live slots

After temporary naming and lifetime elaboration, no cleanup target equals
a source place in the expression’s live list. The elaborator represents
container and alias dependencies through canonical storage slots. The
complete target traversal includes nested indices, deferred operand loads
and both sides of short-circuit expressions. The theorem covers every
source expression (`sourceExpr_keeps_live_slot`, #38).
