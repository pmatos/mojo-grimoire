# Scalar expression statements

The shared internal fragment `OpFunctions` admits an ordinary scalar
expression on a line of its own (#36, step 3). Examples include a plain
place read, `i + bump(i)` where `bump` updates its `mut` parameter, and
`-i`. The pinned fragments continue to have their existing definitions.

`checkedScalarExprStmt` extracts the expression's type and leaves the
checker's variable state as it was. Calls use the existing return-origin
check. `RunsStmt.expr` evaluates the expression at a smaller fuel and
proves that discarding its result keeps the frame. It retains any writes
that evaluating the expression makes via scalar `mut` arguments.
`tempStmt_struct` and `elabStmt_struct` keep the syntax of the statement.
