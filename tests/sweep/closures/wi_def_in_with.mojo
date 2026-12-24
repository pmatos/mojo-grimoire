struct M(Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __enter__(self) -> Int:
        print("enter", self.n)
        return self.n
    def __exit__(self):
        print("exit", self.n)
    def __deinit__(deinit self):
        print("del", self.n)

struct T(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __init__(out self, *, copy: Self):
        self.n = copy.n
        print("copy", self.n)
    def __deinit__(deinit self):
        print("t del", self.n)

struct W(Movable):
    var t: T
    def __init__(out self, n: Int):
        self.t = T(n)
    def __enter__(var self) -> Self:
        print("in", self.t.n)
        return self^
    def __deinit__(deinit self):
        print("w del", self.t.n)

def apply[F: def(a: Int) -> Int](f: F, x: Int) -> Int:
    return f(x)

def main():
    var k = 5
    with M(3) as x:
        def f(a: Int) {imm k, var x} -> Int:
            return a + k + x
        print(f(1))
        print(apply(f, 2))
    print(k)
