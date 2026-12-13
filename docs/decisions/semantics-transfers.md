# Current decisions: transfers that do not move

This page continues [semantics.md](semantics.md#the-static-checker) with
how the checker reads a transfer `p^` that does not move: `p^` of a value
with no ownership to give up, `p^` followed by a field or a method, a
bare `p^` that a call, comparison or truth test borrows, and a returned
`p^` in a function that returns a reference. It was split from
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
  (#572).
- A call borrows a bare `p^` passed to a `read` or `ref` parameter, including
  `self`, and the compiler warns that the transfer has no effect. Passed
  `mut`, it is `immutablePlace`, and passed `var` or `deinit`, it moves.
  The built-ins `print` and `len` borrow it, including a `print` used for
  its `None` result. Inference gives these arguments the place
  `transferred p`, so `print(xs^, xs.pop())` reads the shortened list
  and `xs` stays usable. A declaration hiding either built-in keeps its
  own conventions. A literal's elements still pass by value. For
  `[x^, x]` the compiler moves `x` after reading both elements, an
  order the model still needs to follow (#758).
- A mixed `and` or `or` borrows a bare `p^` on the left with no warning,
  even for a `var` or `deinit self` of `__bool__`, which takes a copy.
  Inference uses `transferred p` here too, so a transfer from a `read`
  parameter or an element is still rejected. On the right, under `not`
  and in a condition, a struct's test follows the convention of `self`.
  When both operands have the same struct type the result is an operand,
  so a bare `p^` on the left moves even for a `read self`. A tested `Int`
  or list is borrowed (#187).
- `return p^` in a function that returns a reference, also inside an `if`
  or a loop, is the place `transferred p` too (#1025): the compiler borrows
  `p`, so the reference names it, its origin is checked as for `return p`,
  and a `mut` argument is not moved. Inference rewrites it, after it has
  made the `^` of an `Int` or a `Bool` the place itself, so the checker,
  elaboration and the interpreter need no case of their own. A `.transfer`
  case in each was rejected: liveness reads `.transfer` as a move. It
  differs from `return p` in two ways, both the compiler's. `p` must be
  whole (`uninitializedUse`) and a value that `p^` could transfer
  (`transferFromBorrowed`, `transferFromElement`), and a borrowed or element
  transfer is reported before the type, the origin and initialization, in
  that order. And a `var` parameter lives until the `return`.
