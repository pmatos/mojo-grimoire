struct T(Copyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __init__(out self, *, copy: Self):
        self.n = copy.n
        print("copy", self.n)
    def __init__(out self, *, deinit move: Self):
        self.n = move.n + 100
        print("move", self.n)
    def __deinit__(deinit self):
        print("del", self.n)

struct M(Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del", self.n)

def ic[F: def() & ImplicitlyCopyable](f: F):
    var g = f
    g()
    f()
    print("ic")

def ec[F: def() & Copyable](f: F):
    var g = f.copy()
    g()
    f()
    print("ec")

def main():
    var x=T(1)
    def f() {var x^}:
        print(x.n)
    var l = [f^]
    var m = l.copy()
    m[0]()
    l[0]()
