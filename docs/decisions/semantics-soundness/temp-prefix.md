# Generated temporary declarations

For accepted source, every temporary-origin declaration generated immediately
before a statement succeeds in the explicit program’s declaration environment
(`TempPrefixPreservation.checkedSource_prefix`). The starting counter and
all higher numbers must be fresh in the current scope. This holds at entry
with ordinary source parameters. The exact resulting state contains the new
blank cells, the remaining counter is still fresh, and checking the full
sequence reduces to checking the single rewritten statement there. The result
covers temporary naming for every constructor, including conditionals and
loops. Acceptance of that rewritten statement and any later last-use drops
remain part of the general body proof (#38).
