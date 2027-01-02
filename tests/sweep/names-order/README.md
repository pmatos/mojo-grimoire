# Name resolution: when a declaration is checked

The second part of the feature of [names](../names/README.md) (#1597). A
program with several errors shows the first that the compiler meets, so
these probes hold two or more errors, or one that only some use brings to
light. Where they can, the errors differ in class, so that the class tells
which came first: `var q: Bool = 3` is `typeMismatch`, and an unknown name
`unknownVariable`.

## Rule

This rule explains the recorded result of every probe in the folder.
**A declaration is checked when something first needs it, and otherwise at
its own turn.** What is needed is only a part of it, and an error is
reported where the declaration stands, before the rest of the code that
needed it.

1. **What a use needs.**
   - *A function*, called, passed or named in any way: the signatures of
     **all** its overloads, with parameter types, defaults and result type,
     and their repeats. Never its body (`fn_*`). One parameter comes after
     the other, each with its type and then its default value, and the result
     last (`sig_*`).
   - *A constant*: its type and its value (`ct_*`), the errors of the value
     first (`constant_c`).
   - *A trait*: its parents where it is named, and one member at a time
     where a member is used (`tr_*`).
   - *A struct*, in three levels (`st_*`):
     - (a) naming it as a type needs the traits after its name, and their
       parents (`st_ann_*`, `st_param_*`);
     - (b) needing what it holds adds its fields and their types, names
       used twice, and the signatures of its initializers and destructor.
       Making a value, copying or moving one, using a member and
       converting to it do that (`st_ctor_*`, `st_copy_*`,
       `st_badattr_*`), and so does a field of a `@fieldwise_init` struct
       (`st_fwfield_*`). The initializers come before the fields
       (`sig_init_field`), and a struct in a list that is a field after the
       last field (`held_*`);
     - (c) using a member adds that member alone, a method with all its
       overloads (`st_method_*`, `st_static_*`, `st_comptime_*`). A field read
       from the struct's name, `S.x`, needs level (b) before that is an
       error (`member_field_*`).

     A body is never needed. A value that a call returns needs nothing of
     its struct where it is stored, passed on or thrown away, and neither
     does an argument that is only read or is moved into the parameter; a
     value alone as a statement, an element of a list or a tuple, `len(xs)`
     and `xs[0]` need level (b) (`need_*`).
   - *A generic type of a struct*, such as `List[S]`, needs level (b) of `S`
     when whether it can be copied or moved depends on `S`, which holds for
     `List`, `Array`, `Optional`, `Dict`, `Span`, tuples and a program's own
     types that say so. It does in a parameter that is only read, a result, a
     field, the brackets of a call (`brackets_*`) and inside another such type;
     it does not in a `var`, `mut` or `ref` parameter or in `var s: List[S]`,
     nor for a pointer or a function type (`su_*`, `ge_*`, `gt_*`, `param_*`).
     What a pointer points to counts on its own: `Pointer[List[S], o]` needs
     level (b) of `S`, `List[Pointer[S, o]]` does not (`su_p_ptrlist_ftype`,
     `su_p_listptr_ftype`).
   - *What a method has in brackets* belongs to its signature: an unknown bound or a name given
     twice is an error at the turn of the method, after all functions, or where
     something calls a method of that name, whatever the arguments (`gx_*`, `gy_*`, `gb_called_*`). In the
     brackets of an initializer it is one at the turn of the struct (`gy_init_*`).
2. **The turns.** What no use brings forward is checked in rounds, each in
   the order of the text.
   - *Round 0*: names used twice at the top level, unless both are
     functions, and unknown modules (`p0_*`, `order_dup_*`).
   - *Round 1*: each name of the file, at its first declaration. A function
     has its signature and then its body checked, one overload after the
     other; a struct has levels (a) and (b); a trait its parents; a constant
     its value; a `from` import the names that its module lacks (`order_*`,
     `p1_*`).
   - *Round 2*, the same order again: a function's `comptime` constants
     that nothing uses, and the members of each struct and trait, each name
     at its first declaration with all its overloads. After a struct's own
     members come the signatures of those that its traits require (`p2_*`,
     `fl_*`, `cf_*`, `order_overloads_method*`).
   - *Then* the check that each struct has all that its traits require,
     `Comparable` among them, in the order of the text (`req_*`).
   - *Round 3*: the unused `comptime` constants of methods
     (`lc_struct_method`, `cf_missing_last`).
   - *Last*: the errors that need the paths of a body, a missing return and
     a variable without a value (`order_flow*`, `p3_*`, `fl_flow`).
3. **Inside a function** the text decides, from left to right. A type
   written after a name comes before the value, and the value before a
   repeated name (`order_annot_value`, `order_dup_local*`,
   `lz_var_ann_order`). A local `comptime` is checked where it is first
   used (`lc_used_then`, `lc_chain`), or in round 2 when it is not used. A
   call that fits no overload, or more than one, is an error before what
   follows it (`call_misfit_*`, `call_ambiguous_*`). A subscript takes its
   receiver, then `__getitem__`, then the index (`receiver*`). In a function
   type a repeated parameter name comes before what follows it
   (`fn_type_dup_*`), and an unnamed parameter after a named one before the
   signature that holds it (`fn_type_order_*`).

   A call tries every overload that takes its number of arguments, in the
   order of the text, even after one that fits. An argument of another type
   needs what the parameter's struct holds, since an initializer could convert
   it, and an argument that does not fit ends the try (`choice_*`). A value
   that a container cannot be made of, as in `var v: List[S] = 3`, is an error
   before what `S` holds, but not when the elements are containers too, as in
   `List[List[S]]` (`given_*`).

   A conformance with a condition, `Copyable where conforms_to(T, Copyable)`, asks for the
   whole of `T`: a use that copies a value of `G[S]` needs level (b) of `S`, while one that
   only names `G[S]` does not (`cond_*`).
4. **A cycle** is reported at the declaration that is entered twice, so
   where it is depends on which one the rounds reach first (`cyc_*`). A trait
   that inherits from itself is one (`trait_cycle_*`), and so is a constant
   that is the size of an array in a struct whose method it calls
   (`constant_held_cycle`).

5. **A name declared twice** is found at one of these moments, wherever the
   text has the second declaration (`twice_*`):
   - *in a file*, before all else, for a struct, a trait or a constant, and
     for any declaration named `std`; a repeated function at the turn of the
     first one;
   - *in a struct*, where what it holds is needed, after the types of its
     fields. A field, a method, a constant and a parameter in brackets are
     alike in this, so a constant declared twice is an error before its
     value. A use that reads such a member through the struct needs the check too;
   - *in a trait*, when a constant is one of the two, at the turn of the
     trait or of a struct that has it, and not where a signature names it.
     Two methods of one name wait for round 2;
   - *in a body*, at the second one. The value of a repeated variable comes
     before that and the value of a repeated constant does not. A parameter
     counts as declared in the outermost block of the body only
     (`twice_body_*`).

`random_*` are ninety programs from a generator of declarations with one to four
errors, each about a name of its own. The predictor of these points gives
the name that the compiler reports in each, and gave it for 400 more,
written after its last change, that are not recorded.

`uses_random_*` are forty programs from a second generator, with no constants
but with all kinds of uses of functions and structs in their bodies. The model
gives the compiler's first error in each, and in each of 250 more, written
after its last change.

`constant_random_*` are forty programs with constants in all places, from the
first generator without default values; the second twenty have constants with
a declared type and constants as sizes of arrays. The model gives the class of
the compiler's first error in each, and in each of 600 more, written after
its last change.

`trait_default_*`, `trait_constant_*` and `constant_*_as_*` are programs whose
error is in a default value or a constant that a trait gives, or in a constant
of another type than the declared one. A trait's default value belongs to the
signature of its method (point 1): a call through a struct that takes the method
needs it, and otherwise it comes in round 2.

## Folded issues

- #790: a struct is checked where an earlier body first refers to it, to
  the level that the use needs (`g790_*`).
- #839: an overloaded method's body is checked with the first declaration of
  its name (`order_overloads_method*`), in round 2. Overloaded functions
  are not: each has its own turn (`order_overloads_fn*`).
- #873: naming a struct in a field checks its traits there (`g873_*`). The
  clash of a field named `copy` is reported after the fields' types, with no
  line.
- #951: a body that uses a method checks the traits of the types in that
  method's signature (`g951_*`), as any type named in a signature that is
  needed.

## Errors with no class yet

An unknown trait after a trait's or struct's name is "module 'p' has no
declaration 'Nope'", with the program's own name for `p` (`tp1`, `tr_*`).
It reads as an unknown name, `unknownVariable`. The others are in
[names](../names/README.md#errors-with-no-class-yet).

## Status

Steps 1 to 5 of the loop are done. Of the 1,715 probes here the model agrees with
1,708. The others wait for another feature, whose issue is beside each in this folder's
`behind.json`: methods that exist only for some types (`cond_*`), the name of a parameter of the struct without `Self.`
in the `where` of an initializer (`cond_init_plain_name`), and a constant of `DType`
that is called (`dtype_constant_called`). In `operator_ever_more` an operator
of `S[k]` gives an `S[k + 1]`, which the model leaves out: it takes an operator
to be reached with its struct, so there would be no last one.
