import MojoGrimoire.Driver.Main

/-!
Tests of loops whose `__next__` returns a reference (#2047), and of writers behind a
reference that a call returns (#2056). The rules are checked by the probes of
`tests/sweep/own-iterators/` and `tests/sweep/writers/`. Each verdict is the pinned
compiler's.
-/

namespace MojoGrimoireTest.Parse.ReturnedElements

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error and the
declaration that it is in. -/
private def result (source : String) : Except (String × String) (List String) :=
  let bad (r : Rejection) := .error (CheckError.className r.error, r.decl)
  match parseSubset source with
  | .error (.rejected r) => bad r
  | .error (.syntax e) => .error ("syntax", e.message)
  | .error (.outside o) => .error ("outside", o.message)
  | .ok prog => match run prog 100000 with
    | .rejected r => bad r
    | .finished out => .ok out
    | _ => .error ("stopped", "")

private def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

private def rejected (source error decl : String) : Bool :=
  match result source with
  | .error e => e == (error, decl)
  | .ok _ => false

-- The name stands for what the reference refers to, and alone it may not change.
#guard prints "struct Tt(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        print(\"new\", n)
        self.n = n
    def __init__(out self, *, copy: Self):
        print(\"copy\", copy.n)
        self.n = copy.n + 100
    def __deinit__(deinit self): print(\"del\", self.n)
struct Itt[m: Bool, //, o: Origin[mut=m]](Movable):
    var i: Int
    var p: Pointer[Rr, Self.o]
    def __init__(out self, p: Pointer[Rr, Self.o]):
        self.i = 0
        self.p = p
    def __deinit__(deinit self): print(\"del It\")
    def __next__(mut self) raises StopIteration -> ref [Self.o] Tt:
        self.i += 1
        if self.i == 1: return self.p[].a
        if self.i == 2: return self.p[].b
        raise StopIteration()
struct Rr(Movable):
    var a: Tt
    var b: Tt
    def __init__(out self):
        self.a = Tt(1)
        self.b = Tt(2)
    def __deinit__(deinit self): print(\"del Rr\")
    def __iter__(ref self) -> Itt[origin_of(self)]: return Itt(Pointer(to=self))
def main():
    var r = Rr()
    for x in r:
        if x.n > 1:
            print(\"big\", x.n)
        else: print(\"s\")
    print(\"end\")
"
  ["new 1", "new 2", "s", "big 2", "del It", "del 1", "del 2", "del Rr", "end"]
#guard rejected "struct Tt(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        print(\"new\", n)
        self.n = n
    def __init__(out self, *, copy: Self):
        print(\"copy\", copy.n)
        self.n = copy.n + 100
    def __deinit__(deinit self): print(\"del\", self.n)
struct Itt[m: Bool, //, o: Origin[mut=m]](Movable):
    var i: Int
    var p: Pointer[Rr, Self.o]
    def __init__(out self, p: Pointer[Rr, Self.o]):
        self.i = 0
        self.p = p
    def __deinit__(deinit self): print(\"del It\")
    def __next__(mut self) raises StopIteration -> ref [Self.o] Tt:
        self.i += 1
        if self.i == 1: return self.p[].a
        if self.i == 2: return self.p[].b
        raise StopIteration()
struct Rr(Movable):
    var a: Tt
    var b: Tt
    def __init__(out self):
        self.a = Tt(1)
        self.b = Tt(2)
    def __deinit__(deinit self): print(\"del Rr\")
    def __iter__(ref self) -> Itt[origin_of(self)]: return Itt(Pointer(to=self))
def f(mut t: Tt): t.n += 1
def main():
    var r = Rr()
    for ref x in r: f(x)
    print(r.a.n)
    for x in r: f(x)
" "immutablePlace" "main"

-- A temporary that the iterator refers to lives until the loop ends, and cannot change.
#guard prints "struct Tt(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        print(\"new\", n)
        self.n = n
    def __init__(out self, *, copy: Self):
        print(\"copy\", copy.n)
        self.n = copy.n + 100
    def __deinit__(deinit self): print(\"del\", self.n)
struct Itt[m: Bool, //, o: Origin[mut=m]](Movable):
    var i: Int
    var p: Pointer[Rr, Self.o]
    def __init__(out self, p: Pointer[Rr, Self.o]):
        self.i = 0
        self.p = p
    def __deinit__(deinit self): print(\"del It\")
    def __next__(mut self) raises StopIteration -> ref [Self.o] Tt:
        self.i += 1
        if self.i == 1: return self.p[].a
        if self.i == 2: return self.p[].b
        raise StopIteration()
struct Rr(Movable):
    var a: Tt
    var b: Tt
    def __init__(out self):
        self.a = Tt(1)
        self.b = Tt(2)
    def __deinit__(deinit self): print(\"del Rr\")
    def __iter__(ref self) -> Itt[origin_of(self)]: return Itt(Pointer(to=self))
def main():
    for var x in Rr():
        x.n += 1
        print(x.n)
    print(\"end\")
"
  ["new 1", "new 2", "copy 1", "102", "del 102", "copy 2", "103", "del 103", "del It", "del 1", "del 2", "del Rr", "end"]
#guard rejected "struct Tt(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        print(\"new\", n)
        self.n = n
    def __init__(out self, *, copy: Self):
        print(\"copy\", copy.n)
        self.n = copy.n + 100
    def __deinit__(deinit self): print(\"del\", self.n)
struct Itt[m: Bool, //, o: Origin[mut=m]](Movable):
    var i: Int
    var p: Pointer[Rr, Self.o]
    def __init__(out self, p: Pointer[Rr, Self.o]):
        self.i = 0
        self.p = p
    def __deinit__(deinit self): print(\"del It\")
    def __next__(mut self) raises StopIteration -> ref [Self.o] Tt:
        self.i += 1
        if self.i == 1: return self.p[].a
        if self.i == 2: return self.p[].b
        raise StopIteration()
struct Rr(Movable):
    var a: Tt
    var b: Tt
    def __init__(out self):
        self.a = Tt(1)
        self.b = Tt(2)
    def __deinit__(deinit self): print(\"del Rr\")
    def __iter__(ref self) -> Itt[origin_of(self)]: return Itt(Pointer(to=self))
def main():
    for ref x in Rr(): x.n += 1
" "immutablePlace" "main"

-- A copy is made where a value is taken.
#guard prints "struct Tt(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        print(\"new\", n)
        self.n = n
    def __init__(out self, *, copy: Self):
        print(\"copy\", copy.n)
        self.n = copy.n + 100
    def __deinit__(deinit self): print(\"del\", self.n)
struct Itt[m: Bool, //, o: Origin[mut=m]](Movable):
    var i: Int
    var p: Pointer[Rr, Self.o]
    def __init__(out self, p: Pointer[Rr, Self.o]):
        self.i = 0
        self.p = p
    def __deinit__(deinit self): print(\"del It\")
    def __next__(mut self) raises StopIteration -> ref [Self.o] Tt:
        self.i += 1
        if self.i == 1: return self.p[].a
        if self.i == 2: return self.p[].b
        raise StopIteration()
struct Rr(Movable):
    var a: Tt
    var b: Tt
    def __init__(out self):
        self.a = Tt(1)
        self.b = Tt(2)
    def __deinit__(deinit self): print(\"del Rr\")
    def __iter__(ref self) -> Itt[origin_of(self)]: return Itt(Pointer(to=self))
def f(var t: Tt): print(\"f\", t.n)
def main():
    var r = Rr()
    for x in r: f(x)
    for var x in r: f(x^)
    print(\"end\")
"
  ["new 1", "new 2", "copy 1", "f 101", "del 101", "copy 2", "f 102", "del 102", "del It", "copy 1", "f 101", "del 101", "copy 2", "f 102", "del 102", "del It", "del 1", "del 2", "del Rr", "end"]

-- An `else`, and a name outside the loop.
#guard prints "struct Tt(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        print(\"new\", n)
        self.n = n
    def __init__(out self, *, copy: Self):
        print(\"copy\", copy.n)
        self.n = copy.n + 100
    def __deinit__(deinit self): print(\"del\", self.n)
struct Itt[m: Bool, //, o: Origin[mut=m]](Movable):
    var i: Int
    var p: Pointer[Rr, Self.o]
    def __init__(out self, p: Pointer[Rr, Self.o]):
        self.i = 0
        self.p = p
    def __deinit__(deinit self): print(\"del It\")
    def __next__(mut self) raises StopIteration -> ref [Self.o] Tt:
        self.i += 1
        if self.i == 1: return self.p[].a
        if self.i == 2: return self.p[].b
        raise StopIteration()
struct Rr(Movable):
    var a: Tt
    var b: Tt
    def __init__(out self):
        self.a = Tt(1)
        self.b = Tt(2)
    def __deinit__(deinit self): print(\"del Rr\")
    def __iter__(ref self) -> Itt[origin_of(self)]: return Itt(Pointer(to=self))
def main():
    var r = Rr()
    for x in r: print(x.n)
    else: print(\"else\")
    print(\"end\")
"
  ["new 1", "new 2", "1", "2", "del It", "del 1", "del 2", "del Rr", "else", "end"]
#guard prints "struct Tt(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        print(\"new\", n)
        self.n = n
    def __init__(out self, *, copy: Self):
        print(\"copy\", copy.n)
        self.n = copy.n + 100
    def __deinit__(deinit self): print(\"del\", self.n)
struct Itt[m: Bool, //, o: Origin[mut=m]](Movable):
    var i: Int
    var p: Pointer[Rr, Self.o]
    def __init__(out self, p: Pointer[Rr, Self.o]):
        self.i = 0
        self.p = p
    def __deinit__(deinit self): print(\"del It\")
    def __next__(mut self) raises StopIteration -> ref [Self.o] Tt:
        self.i += 1
        if self.i == 1: return self.p[].a
        if self.i == 2: return self.p[].b
        raise StopIteration()
struct Rr(Movable):
    var a: Tt
    var b: Tt
    def __init__(out self):
        self.a = Tt(1)
        self.b = Tt(2)
    def __deinit__(deinit self): print(\"del Rr\")
    def __iter__(ref self) -> Itt[origin_of(self)]: return Itt(Pointer(to=self))
def main():
    var r = Rr()
    var t = Tt(0)
    for t in r: print(t.n)
    print(t.n)
"
  ["new 1", "new 2", "new 0", "1", "2", "del It", "del 1", "del 2", "del Rr", "0", "del 0"]

-- A writer behind a reference.
#guard prints "struct Bff(Writer):
    var s: String
    def __init__(out self): self.s = \"\"
    def write_string(mut self, string: StringSpan): self.s += \"[\" + string + \"]\"
struct H2:
    var b: Bff
    var t: String
    def __init__(out self):
        self.b = Bff()
        self.t = \"\"
    def get(mut self) -> ref[self.b] Bff: return self.b
    def txt(mut self) -> ref[self.t] String: return self.t
def main():
    var h = H2()
    h.get().write(\"a\", 1)
    print(h.b.s)
"
  ["[a][][1]"]

-- Of several getters beside a setter, the one that fits the indices is called, late.
#guard prints "struct Gg(Movable):
    var n: Int
    def __init__(out self): self.n = 1
    def __getitem__(self, i: Int) -> Int:
        print(\"g1\", i)
        return self.n
    def __getitem__(self, i: Int, j: Int) -> Int:
        print(\"g2\", i, j)
        return self.n * 10
    def __setitem__(mut self, i: Int, v: Int): print(\"s1\")
    def __setitem__(mut self, i: Int, j: Int, v: Int): print(\"s2\")
def bump(mut g: Gg) -> Int:
    print(\"bump\")
    g.n += 1
    return g.n
def main():
    var g = Gg()
    print(g[1, 2], bump(g), g[3])
    var x = g[1, 2] + bump(g)
    print(x)
"
  ["bump", "g2 1 2", "g1 3", "20 2 2", "bump", "g2 1 2", "33"]

end MojoGrimoireTest.Parse.ReturnedElements
