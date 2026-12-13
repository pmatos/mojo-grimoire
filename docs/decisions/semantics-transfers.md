# Current decisions: transfers that do not move

This page continues [semantics.md](semantics.md#the-static-checker) with
how the checker reads a transfer `p^` that does not move: `p^` of a value
with no ownership to give up, `p^` followed by a field or a method, and a
bare `p^` on an operand that a comparison borrows. It was split from
`semantics.md` to keep that page within the file-size budget.

- For a type used by value, `p^` is the place `p`. This holds for
  `Int`, `Bool`, `None` (#131) and a `TrivialRegisterPassable` struct
  (#217). The compiler warns that the transfer has no effect and uses
  `p` as if `^` were absent. The place keeps its value and is read when
  other places are. It may be a `read` parameter, a field of one, a
  reference, an element of a list or an array, or a field of an element.
  A mutable `p` may still be passed to a `mut` parameter.
  Inference rewrites `p^` to `p` (#50, #43), even before a field or
  method (#147). The core calculus's transfer always moves. For a
  parameter `x: Int` and a list `n: List[Int]`, both
  `x^.nope` and `n[0]^.nope` report `unknownAttribute` on `Int`.
- A transfer of an element or a field of one whose type is not used by
  value is `transferFromElement`, even when the element is a copyable
  or implicitly copyable struct or is itself a list (#105). The
  compiler rejects it once it has typed the place, its
  variable, fields and indices, whose own type errors, implicit copies,
  transfers and exclusivity come first: before it looks at what is
  initialized or invalidated, the list or an index, at a constant index
  out of range, and at the `mut` parameter it may be passed to, also
  through a reference. The model does the same (#119), in the order of
  [semantics-error-order.md](semantics-error-order.md#transfers-of-an-element). Any
  other place is typed in the same order from its variable outward
  ([semantics-error-order-place.md](semantics-error-order-place.md)).
- For a type not used by value, `p^` followed by a field or a method,
  `p^.f` or `p^.m(…)`, is the place `transferred p` (#66). The compiler
  warns that the transfer has no effect and borrows `p`. The field
  `p^.f` is `p.f`, read, copied or
  passed as that place is, and `p^.m(…)` calls `m` on `p`. `p` must be
  whole (`uninitializedUse`) and a value that `p^` could transfer: not a
  `read` or `ref` parameter (`transferFromBorrowed`), nor an element
  (`transferFromElement`), nor a reference bound with `ref`
  (`transferFromElement`, reported before whether its origins are whole,
  [semantics-references.md](semantics-references.md#references)).
  Nothing may change through it:
  assigning to `p^.f`, `p^.f += 1`, passing it `mut`, and a `mut self`
  method are `immutablePlace`. A method that takes `var self` consumes
  `p`, once the arguments are read, and the receiver counts as passed
  `mut` for argument exclusivity; on `p^.f` it copies the field, which
  must be implicitly copyable. `p^.f^` moves the field `p.f`. The
  compiler lets `ref r = p^.f` change `p.f` through `r`, and so does the
  model. `p^.f` passed to a `ref` parameter, and `p^` as the receiver
  of a `ref self` method, pass on an immutable reference, and the call
  changes nothing
  (#91, [semantics-references.md](semantics-references.md#references)).
- A bare `p^` on an operand of a comparison, `<`, `<=`, `>`, `>=`, `==`
  or `!=`, that takes it by `read` or `ref` is the place `transferred p`
  too (#84): the compiler warns that the transfer has no effect, and `p`
  stays usable. That is either operand of an array's or a list's
  comparison, and of a struct's method whose parameter for it, `self` or
  `other`, is `read` or `ref`, in any expression or condition. `p^ == x`
  is XOR followed by a prefix `==`, outside the subset as the compiler
  rejects it, so on the left of `==` the operand is `(p^)`. One passed
  to a `var` parameter moves the value, once the call's arguments have
  been read: Mojo makes the move after the late getters of the arguments
  (#572). A bare `p^` passed to a `read` or `ref` parameter of a call, or
  as the receiver of a `ref self` method, is borrowed, and the compiler
  warns that the transfer has no effect; one passed `mut` is
  `immutablePlace` ([semantics.md](semantics.md#the-static-checker)). A
  bare `p^` passed to `print` or `len`, or as a struct's `__bool__`
  operand of `and`, `or` and `not`, still moves; the rest of #84 covers
  those. A tested `Int` or list is borrowed (#187).
