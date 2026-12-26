import MojoGrimoire.Check.NumberCalls
import MojoGrimoire.Core.Optional
import MojoGrimoire.Parse.Library
import MojoGrimoire.Parse.AssertSource
import MojoGrimoire.Parse.BitSource
import MojoGrimoire.Parse.MathSource
import MojoGrimoire.Parse.VectorSource
import MojoGrimoire.Parse.PointerOrigins
import MojoGrimoire.Parse.ArraySource
import MojoGrimoire.Parse.ListSource
import MojoGrimoire.Parse.SortSource

/-!
The text of the functions of the prelude (#1824), in the language itself.

Each function has one declaration for each list of types of its arguments
that a program calls it with, `F` standing for its name and `T` for the type
of its first argument. So a program sees every copy, move, comparison and
death that these texts write out, by the rules of the statements in them.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The parameters `a0: T, a1: T, …` of a function of `n` arguments. -/
def sameParams (n : Nat) : String := ", ".intercalate ((List.range n).map fun k => s!"a{k}: T")

/-- `min`, or `max` when `greatest` holds, of `n` arguments that are not two
numbers: a copy of the first, which each later one replaces that goes before
it, or after it. What is left at the end is copied once more. -/
def scanSource (greatest : Bool) (n : Nat) : String :=
  let test (k : Nat) := if greatest then s!"a{k} > result" else s!"a{k} < result"
  String.join <|
    [s!"def F({sameParams n}) -> T:\n", "    var result = a0.copy()\n"] ++
    ((List.range n).drop 1).map (fun k =>
      s!"    if {test k}:\n        _ = result^\n        result = a{k}.copy()\n") ++
    ["    return result.copy()\n"]

/-- `min`, or `max` when `greatest` holds, of two numbers: a NaN loses
against a number. -/
def chosenSource (greatest : Bool) : String :=
  let test := if greatest then "a0 > a1" else "a0 < a1"
  "def F(a0: T, a1: T) -> T:
    if a0 != a0:
        return a1
    if a1 != a1 or " ++ test ++ ":
        return a0
    return a1
"

/-- `min`, or `max` when `greatest` holds, of two values of `Bool`. -/
def chosenBoolSource (greatest : Bool) : String :=
  "def F(a0: Bool, a1: Bool) -> Bool:
    return a0 " ++ (if greatest then "or" else "and") ++ " a1
"

/-- `abs` of a number whose type has a sign. The zero with a sign loses it. -/
def absSource : String := "
def F(value: T) -> T:
    if value <= 0:
        return 0 - value
    return value
"

/-- `abs` of a value that is its own: an unsigned number. -/
def unsignedAbsSource : String := "
def F(value: T) -> T:
    return value
"

/-- `abs` or `round` of a struct, which its method `m` gives. -/
def structMethodSource (m : Name) : String := "
def F(value: T) -> T:
    return value." ++ m ++ "()
"

/-- `round` of a floating-point number, to the nearest whole number or to
`ndigits` digits after the point. -/
def roundFloatSource (digits : Bool) : String :=
  if digits then "
def F(number: T, ndigits: Int) -> T:
    var scale = T(10) ** ndigits
    return Nearest(number * scale) / scale
" else "
def F(number: T) -> T:
    return Nearest(number)
"

/-- `round` of an integer, which rounds down to a multiple of a power of
ten when `ndigits` is negative. -/
def roundIntSource (digits : Bool) : String :=
  if digits then "
def F(number: T, ndigits: Int) -> T:
    if ndigits >= 0:
        return number
    var unit = T(10) ** -ndigits
    if unit == 0:
        return number
    return number - number % unit
" else "
def F(number: T) -> T:
    return number
"

/-- `divmod` of two integers, which gives two zeros for a zero divisor. -/
def divmodIntSource : String := "
def F(numerator: T, denominator: T) -> Pair:
    if denominator == 0:
        return (T(0), T(0))
    return (numerator // denominator, numerator % denominator)
"

/-- `divmod` of two floating-point numbers. -/
def divmodFloatSource : String := "
def F(numerator: T, denominator: T) -> Pair:
    var rest = numerator % denominator
    var quotient = Trunc(numerator / denominator)
    if rest != 0 and (numerator < 0) != (denominator < 0):
        quotient -= 1
    return (quotient, rest)
"

/-- `pow` of a base, an exponent and a modulus. Where there is no such
power, the call ends the program as a negative power of an integer does. -/
def powModSource : String := "
def F(base: T, exp: T, mod: T) -> T:
    if not HasPowMod(base, exp, mod):
        return T(2) ** -1
    return PowMod(base, exp, mod)
"

/-- The method `g` of a reflected operator of numbers, such as `__rsub__`, called on a
receiver that runs before its operand (`MojoGrimoire.Parse.TyEnv.numberMethod`). -/
def reflectedSource (g : Name) : Option String :=
  (reflectedOps.find? (·.1 == g)).map fun (_, op) =>
    s!"\ndef F(value: T, lhs: T) -> T:\n    return lhs {op} value\n"
where
  /-- The methods, each with its operator. -/
  reflectedOps : List (Name × String) :=
    [("__radd__", "+"), ("__rsub__", "-"), ("__rmul__", "*"), ("__rfloordiv__", "//"), ("__rmod__", "%"),
     ("__rtruediv__", "/"), ("__rpow__", "**"), ("__rand__", "&"), ("__ror__", "|"), ("__rxor__", "^"),
     ("__rlshift__", "<<"), ("__rrshift__", ">>")]

/-- What the names in the text of `chr` stand for: the functions of the number
of a codepoint. -/
def codepointNames : Ty → List (Name × Ty)
  | .num t => [("Chr", .struct (numberCallee "chr" t)), ("HasChr", .struct (numberCallee "haschr" t))]
  | _ => []

/-- `chr` of the number of a codepoint. A number of none ends the program. -/
def chrSource : String := "
def F(c: T) -> String:
    if not HasChr(c):
        return String(T(2) ** -1)
    return Chr(c)
"

/-- `swap` of two places. -/
def swapSource : String := "
def F(mut lhs: T, mut rhs: T):
    var held = lhs^
    lhs = rhs^
    rhs = held^
"

/-- `any`, or `all` when `every` holds, of what a loop walks. -/
def anySource (every : Bool) : String :=
  let (test, found, last) := if every then ("not x", "False", "True") else ("x", "True", "False")
  s!"def F(iterable: T) -> Bool:\n    for x in iterable:\n        if {test}:\n            return {found}\n    return {last}\n"

/-- `any` and `all` of one number: whether it is not zero. -/
def anyNumberSource : String := "
def F(iterable: T) -> Bool:
    return Bool(iterable)
"

/-- The digits of an integer in the base `b`, after its sign and a prefix. -/
def digitsSource (b : Nat) : String := "
def F(value: T, prefix: String) -> String:
    if value < 0:
        return String(\"-\", prefix, Digits(value, " ++ toString b ++ "))
    return String(prefix, Digits(value, " ++ toString b ++ "))
"

/-- `assert`, which has read its condition and its message once its arguments
are evaluated. Assertions are off, so it does nothing with them. -/
def uncheckedSource (message : Bool) : String :=
  "def F(cond: Bool" ++ (if message then ", msg: M" else "") ++ "):\n    pass\n"

/-- The base of the digits that the function `g` of the prelude writes, and
what it writes before them unless told otherwise. -/
def digitBase? (g : Name) : Option (Nat × String) :=
  [("hex", 16, "0x"), ("bin", 2, "0b"), ("oct", 8, "0o")].lookup g

/-- `exit` with a code: the run ends there. No statement after that runs, so
the loop, which has no end, is never reached. -/
def exitSource : String := "
def F(code: T) -> Never:
    Stop(Int(code))
    while True:
        pass
"

/-- `prefetch` of a pointer to a number: it reads the pointer, and not what
is behind it. -/
def prefetchSource : String := "
def F(addr: Pointer[T, _]):
    pass
"

/-- The text of the function `g` of `blockFunctions` (#1822), for pointers to
values of the type `T`. What copies memory does not run what copies or moves a
value. -/
def blockSource? : Name → Option String
  | "unsafe_memcpy" => some "
def F(dest: MutPointer[T, _], src: Pointer[T, _], count: Int):
    dest._copy(src, count)
"
  | "unsafe_memmove" => some "
def F(dest: MutPointer[T, _], src: ImmPointer[T, _], count: Int):
    dest._copy(src, count)
"
  | "unsafe_memset" => some "
def F(ptr: MutPointer[T, _], value: UInt8, count: Int):
    ptr._fill(value, count)
"
  | "unsafe_memset_zero" => some "
def F(ptr: MutPointer[T, _], count: Int):
    ptr._fill(0, count)
"
  | "unsafe_memcmp" => some "
def F(s1: ImmPointer[T, _], s2: ImmPointer[T, _], count: Int) -> Int:
    return s1._compare(s2, count)
"
  | "unsafe_destroy_n" => some "
def F(pointer: MutPointer[T, _], count: Int):
    for i in range(count):
        pointer.unsafe_offset(i).unsafe_deinit_pointee()
"
  | "unsafe_uninit_move_n" => some "
def F(dest: MutPointer[T, _], src: MutPointer[T, _], count: Int, overlapping: Bool):
    var back = overlapping and dest._address() > src._address()
    for i in range(count):
        var k = count - 1 - i if back else i
        dest.unsafe_offset(k)._write(src.unsafe_offset(k).unsafe_take_pointee())
"
  | "unsafe_uninit_copy_n" => some "
def F(dest: MutPointer[T, _], src: ImmPointer[T, _], count: Int, overlapping: Bool):
    var back = overlapping and dest._address() > src._address()
    for i in range(count):
        var k = count - 1 - i if back else i
        dest.unsafe_offset(k)._write(src.unsafe_offset(k)[].copy())
"
  | "swap_pointees" => some "
def F(a: MutPointer[T, _], b: MutPointer[T, _]):
    var held = a.unsafe_take_pointee()
    a._write(b.unsafe_take_pointee())
    b.unsafe_write(held^)
"
  | "unsafe_write_move_from" => some "
def F(dest: MutPointer[T, _], src: MutPointer[T, _]):
    dest._write(src.unsafe_take_pointee())
"
  | "forget_deinit" => some "
def F(var value: T):
    Pointer[T, MutUntrackedOrigin].unsafe_dangling()._new(1)._write(value^)
"
  | _ => none

/-- The dictionary `T3` from each element of the iterable `T` to a copy of a value of
the type `T2`. An iterable of its `own` gives its elements up, and one that is
borrowed copies of them. -/
def dictOfSource (own : Bool) : String :=
  let (keys, loop) := if own then ("var keys: T", "    for var key in keys^:\n        var given = key^\n")
    else ("keys: T", "    for key in keys:\n        var given = key.copy()\n")
  "def F(" ++ keys ++ ", value: T2) -> T3:\n    var result = T3()\n" ++ loop ++
    (if own then "" else "        var held = given^\n") ++
    s!"        var stored = {if own then "given" else "held"}^\n        result.__setitem__(stored^, value.copy())\n    return result^\n"

/-- The text of the function `g` of the prelude for arguments of the types
`ts`, if it takes them. -/
def functionSource (g : Name) (ts : List Ty) : Option String :=
  match g, ts with
  | "exit", _ => some exitSource
  | "prefetch", _ | "prefetch_write", _ => some prefetchSource
  | "min", [.num _, .num _] | "max", [.num _, .num _] => some (chosenSource (g == "max"))
  | "min", [.bool, .bool] | "max", [.bool, .bool] => some (chosenBoolSource (g == "max"))
  | "min", _ | "max", _ => some (scanSource (g == "max") ts.length)
  | "abs", [.num (.int k)] => some (if k.signed then absSource else unsignedAbsSource)
  | "abs", [.num _] => some absSource
  | "abs", [_] => some (structMethodSource "__abs__")
  | "round", .num (.int _) :: us => some (roundIntSource (!us.isEmpty))
  | "round", [.struct _] => some (structMethodSource "__round__")
  | "round", _ :: us => some (roundFloatSource (!us.isEmpty))
  | "divmod", .num (.int _) :: _ => some divmodIntSource
  | "divmod", _ => some divmodFloatSource
  | "pow", _ => some powModSource
  | "swap", _ => some swapSource
  | "copied", _ | "given", _ | "moved", _ => some "\ndef F(var value: T) -> T:\n    return value^\n"
  | "deinit", _ => some "\ndef F(var value: T):\n    pass\n"
  | "chr", _ => some chrSource
  | "any", [.num _] | "all", [.num _] => some anyNumberSource
  | "any", _ | "all", _ => some (anySource (g == "all"))
  | "assert", _ :: us => some (uncheckedSource (!us.isEmpty))
  | "listEachClosure", _ :: _ :: held => some (eachClosureSource (heldVars held))
  | "viewSearchClosure", _ :: _ :: held => some (searchSource (some (heldVars held)))
  | "listWalked", [t, _] => some (walkedSource (isOptionalTy t))
  | "arrayFilled", [.array _ n] => some (filledArraySource n)
  | "arrayMade", [.array _ n] => some (madeArraySource n)
  | "arrayEach", [.array _ n] => some (eachArraySource true n)
  | "arrayEachRead", [.array _ n] => some (eachArraySource false n)
  | "arrayDefault", [.array t n] => some (builtArraySource n "" (if isOptionalTy t then "None" else "Element()"))
  | "arrayBuilt", [.array _ n] => some (builtArraySource n "fill_with: def(Int) thin -> Element" "fill_with(i)")
  | "listOf", _ => some listOfSource
  | "indexCast", _ => some castIndexSource
  | "tupleReversed", [_, _, .array _ n] => some (tupleReversedSource n)
  | "tupleJoined", [_, _, _, .array _ n, .array _ k] => some (tupleJoinedSource n k)
  | "optionalMapped", _ :: .struct r :: _ => some (optionalMappedSource (.struct r == optionalOf .noneType))
  | "optionalKept", _ | "optionalPassed", _ => some (optionalKeptSource (g == "optionalPassed"))
  | "dictOf", _ | "dictOfOwn", _ => some (dictOfSource (g == "dictOfOwn"))
  | "flush", [_] => some "def F(flush: T) -> String:\n    return ''\n"
  | "otherType", [_] => some "def F() -> T:\n    _typeMissing()\n    return F()\n"
  | _, _ => arraySource? g ts <|> listSource g (ts.length - 1) <|> (digitBase? g).map (fun (b, _) => digitsSource b) <|>
      sortFunction? g (ts.length == 2) <|> blockSource? g <|> mathSource g ts <|> assertSource g ts <|> bitSource g <|>
      reflectedSource g

/-- What the names in the texts of functions stand for beside `F` and `T`:
the type of the pairs of `T`, that of the message of an `assert`, the functions
of numbers of the type `T`, what the texts of `sort` name, and the type of the
elements of an array `T`. A later type is `T1`, `T2` and so on. -/
def functionNames (ts : List Ty) : List (Name × Ty) :=
  let t := ts.headD .unknown
  let numbers := match t with
    | .num t => (exactNames ++ bitNames ++ [("Nearest", "nearest"), ("Trunc", "trunc"), ("Digits", "digits"), ("PowMod", "powmod"),
        ("HasPowMod", "haspowmod")]).map
        fun (x, f) => (x, Ty.struct (numberCallee f t))
    | _ => [("Part", "sort_part"), ("Less", "sort_less"), ("Insert", "sort_insert"), ("Merge", "sort_merge")].map (fun (x, g) =>
          (x, Ty.struct (functionName g (ts.map Print.tyText)))) ++
        [("Swap", .struct (functionName "sort_swap" [Print.tyText t])), ("L", t), ("Order", ts.getLastD .unknown)]
  let numbers := match t with
    | .array u _ => ("Element", u) :: numbers
    | _ => numbers
  (heldVars (ts.drop 2)).zipIdx.map (fun ((_, _, t), i) => (s!"Held{i}", t)) ++ ("Never", .struct neverName) :: ("Stop", .struct (numberCallee "stop" (.int .int))) ::
    ("Pair", .struct (tupleName [Print.tyText t, Print.tyText t])) ::
    ("Close", .struct (functionName "isclose" ([t, t, .num (.float .float64), .num (.float .float64), .bool].map Print.tyText))) ::
    ("M", if ts.length > 2 then ts.getD 1 t else ts.getLastD .unknown) :: numbers ++ (ts.zipIdx.drop 1).map fun (t, i) => (s!"T{i}", t)

/-- A function that only reads `n` values, which keeps them alive until it runs:
a t-string holds the values of its holes together (#1820). -/
def holdSource (n : Nat) : String :=
  s!"def F({", ".intercalate ((List.range n).map fun i => s!"x{i}: T{i}")}):\n    pass\n"

/-- The declaration of the function named `f`, the function `g` of the
prelude for arguments of the types `ts`. -/
def functionDecl (f g : Name) (ts : List Ty) : Option FunDecl := do
  let t ← ts.head?
  if g == "hold" then return (← (← libraryText (("F", .struct f) :: ts.zipIdx.map fun (t, i) => (s!"T{i}", t))
    (holdSource ts.length)).funs.head?)
  if let some (names, source) := vectorSourceOf g ts then
    return (← (← libraryText (("F", .struct f) :: names) source).funs.head?)
  let apart := [("Whole", unpackName), ("More", nestedName unpackName unpackName 1)].map fun (x, h) => (x, Ty.struct (ownedUnpack h))
  let prog ← libraryText (("F", .struct f) :: ("T", t) :: apart ++ codepointNames t ++ functionNames ts) (← functionSource g ts)
  prog.funs.head?.map (FunDecl.origins prog)

end MojoGrimoire.Parse
