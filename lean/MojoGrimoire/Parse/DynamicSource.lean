import MojoGrimoire.Core.Foreign

/-!
Shared libraries that a program opens while it runs, `OwnedDLHandle` of
`std.ffi` (#2506), as declarations in the language itself. The rule is in
`tests/sweep/dynamic-libraries/README.md` and `tests/sweep/dynamic-calls/README.md`.

A handle holds the word by which C names its library, and a function of one holds a
pointer to the handle, which keeps that alive, and its address. The functions
that start with `_library` have names that no program can write
(`MojoGrimoire.Parse.smallTokens`): `MojoGrimoire.Check.dynamicSig` has the types
of those that work on libraries, and `_libraryCall` calls the function at an
address (`MojoGrimoire.Comptime.addressCall`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- `get_symbol` of a handle, where `origin` is that of the data in the library. The two forms have one body:
a call of the first from the second is one more generic function to check. -/
def symbolSource (receiver origin : String) : String :=
  let form (parameters found : String) : String := s!"
    def get_symbol[T: AnyType]({receiver}, {parameters}) -> Optional[Pointer[T, {origin}]]:
        var found = String({found})
        if not _libraryHas(self._library, found):
            return None
        return Pointer[T, {origin}](unsafe_from_address=_librarySymbol(self._library, found))
"
  form "name: StringSpan" "name" ++ form "*, cstr_name: CStringSpan" "cstr_name"

/-- What a handle of either type does with the names of its library. -/
def lookupSource : String := "
    def __bool__(self) -> Bool:
        return self._library != 0

    def check_symbol(self, var name: String) -> Bool:
        return _libraryHas(self._library, name)

    def call[name: StaticString, ReturnType: RegisterPassable = NoneType, *Ts: AnyType](self, *args: *Ts) -> ReturnType:
        return _libraryCall[ReturnType](_librarySymbol(self._library, name), *args)
"

/-- `OwnedDLHandle`, the functions that it gives, and what `borrow` gives. A function type
with the conventions of C is no result that `get_function` takes, and what that of a borrowed
handle takes: `dlsym` of C gives the function. `get_symbol` and `borrow` cost time to check, and are here
only for a program that `names` them. -/
def handleTypeSource (names : Name → Bool) : String :=
  let symbols (receiver origin : String) := if names "get_symbol" then symbolSource receiver origin else ""
  let borrows := names "borrow"
  "
from std.ffi import CStringSpan

trait _triviallyForC(AnyType):
    pass

struct OwnedDLHandle(Movable, Boolable):
    var _library: Int

    def __init__[T: PathLike](out self, path: T, flags: Int = 258) raises:
        self._library = _libraryOpen(path.__fspath__(), flags)

    def __init__(out self, flags: Int = 258) raises:
        self._library = _libraryOpen(\"\", flags)

    def __init__(out self, *, unsafe_uninitialized: Bool):
        self._library = 0

    def __deinit__(deinit self):
        _libraryClose(self._library)
" ++ (if borrows then "
    def borrow(self) -> _DLHandle:
        return _DLHandle(self._library)
" else "") ++ lookupSource ++ symbols "ref self" "origin_of(self)" ++ "
    def get_function[ReturnType: RegisterPassable = NoneType](self, var name: String) raises -> _DLCallable[ReturnType, origin_of(self)]:
        comptime assert not conforms_to(ReturnType, _triviallyForC)
        if not _libraryHas(self._library, name):
            raise Error(\"symbol not found: \", name)
        return _DLCallable[ReturnType, origin_of(self)](Pointer(to=self), _librarySymbol(self._library, name))

@fieldwise_init
struct _DLCallable[ReturnType: RegisterPassable, origin: ImmOrigin](TrivialRegisterPassable):
    var _owner: Pointer[OwnedDLHandle, Self.origin]
    var _address: Int

    def __call__[*Ts: AnyType](self, *args: *Ts) -> Self.ReturnType:
        return _libraryCall[Self.ReturnType](self._address, *args)
" ++ if !borrows then "" else "
@fieldwise_init
struct _DLHandle(Boolable, TrivialRegisterPassable):
    var _library: Int

    def close(mut self):
        _libraryClose(self._library)
        self._library = 0

    def get_function[T: TrivialRegisterPassable](self, var name: String) -> T:
        comptime assert conforms_to(T, _triviallyForC)
        _ = _librarySymbol(self._library, name)
        return _libraryCall[T](_librarySymbol(0, \"dlsym\"), self._library, name.as_c_string_span())
" ++ lookupSource ++ symbols "self" "MutUntrackedOrigin"

/-- The text of the name `x` of `dynamicNames`, for a program that `names` some words. -/
def dynamicSource (names : Name → Bool) (x : Name) : String :=
  match x with
  | "RTLD" => "
struct RTLD:
    comptime LAZY = 1
    comptime NOW = 2
    comptime LOCAL: Int = 0
    comptime GLOBAL: Int = 256
    comptime NODELETE: Int = 4096
"
  | "default_rtld" | "DEFAULT_RTLD" => s!"
comptime {x}: Int = 258
"
  | _ => handleTypeSource names

end MojoGrimoire.Parse
