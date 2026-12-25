# Feature: a part that dies on its own where paths split

Probes of #1592, when values are destroyed
([destruction](../destruction/README.md), rule 5), in the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). They
ask when the compiler rejects a program because one path replaces a part of a
value while another replaces the field that holds the part. They come from a
generated program that the model rejected and the compiler accepts (#2046).

## Rule

This rule explains the recorded result of every probe in this folder.

1. **The start of a path.** A value that is replaced dies at its last use. If
   nothing on a path uses it before it is replaced, it dies where that path
   starts.

2. **Where two paths cross.** Where paths split, the program is rejected as
   `partiallyDestroyed` when one path starts with the death of a part, say
   `u.p.c`, and another with the death of a field of a variable that holds
   it, `u.p` (`plain_cross`, `part_set_raise`, `sets_raise`). A path that
   uses the part first is fine, since the part then dies after that use
   (`plain_read_set`, `raise_read`, `if`). So is a path that replaces the
   variable itself, `u = ...` (`whole_var_part`), and one where nothing
   dies.

3. **Where paths split.** They split
   - at an `if` (`plain_cross`, `and`), but not at one whose test is
     a constant (`true`);
   - at the test of a loop, into the body and what follows the loop
     (`while_split`, `while_split_rev`);
   - at each statement or test that may raise, into what follows it and the
     handler or the cleanup that the error enters (`part_set_raise`,
     `handler_part`, `cond_raise`, `method_raise`, `while_raise`). A body
     and its cleanup are no two paths by themselves (`if_then_set_raise`
     next to `if`).

4. **An assignment that may raise.** `u.p.c = g3(b)` replaces `u.p.c` only
   where `g3` returns. So its old value dies on its own on that path, and
   crosses a cleanup that replaces `u.p` (`assign_raise`,
   `assign_raise_whole`).

5. **Parts that never count.** The end of a number, a vector, a `Bool` or a
   struct that is `TrivialRegisterPassable` does nothing, so such a part
   never crosses (`type_f`, `type_u8`, `type_simd`, `type_bool`,
   `type_regpass`). Any other part does, also a struct that holds only an
   `Int` and one that is only `RegisterPassable` (`type_struct`,
   `type_regp2`), an `Optional`, a `List` and a `String` (`type_opt`,
   `type_list`, `type_str`).

The same holds for a `mut` parameter (`mut_*`).

## Status

The model follows the rule since it was found. It is behind on one probe
(`behind.json`): in `loop_set2`, the end of a round leads back to the test of
the loop, and only there does the death of the part after the loop meet that
of its holder in the next round. The model accepts it.

A tuple as the part crashes the compiler, so no probe has one.
