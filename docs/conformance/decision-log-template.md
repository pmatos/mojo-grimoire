# Decision-log entry template

Each entry of [the decision log](decision-log.md) is a heading and a short
summary there, and a page of its own, `decision-log-dNNNN.md`, that holds
its fields (#853).

In the log:

```markdown
### D-NNNN: <short title>

Compiler bug, ruled on YYYY-MM-DD (#N), provisional: <what the compiler
does>; <what the model does>.
[The entry](decision-log-dNNNN.md).
```

On its page, `decision-log-dNNNN.md`:

```markdown
# D-NNNN in detail: <short title>

<One paragraph that links the entry's heading in the log.>

## Summary

- Date: YYYY-MM-DD
- Mojo release and commit: <version> (<sha>)
- Program: <path to the test program>
- Compiler: <what the compiler does>
- Model: <what the model does>
- Classification: compiler bug, ruled by the human on YYYY-MM-DD (#N)
- Decision and rationale: <what the fixed compiler does, which the model does from now on, and the evidence for it>
- Upstream report: <a link to compiler-bugs/dNNNN.json, which holds the draft, its status and, once filed, its link>

## Programs, Compiler, Evidence, ...

<The detail that the summary links.>
```
