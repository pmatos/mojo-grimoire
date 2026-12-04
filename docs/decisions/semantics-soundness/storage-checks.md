# Storage checks

Every storage check uses the same declaration information after elaboration.
For all initial checker states, explicit destruction, scope exit and function
exit return the same result and record the same instantiation events. When a
place itself is elaborated, its field path, type and index shape agree, and
reading, copying or transferring its storage preserves every successful result
and final state. Its index operands are checked as expressions (#38).
