struct S(Copyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del", self.n)

def h(s: S) -> S:
    print("h", s.n)
    return S(s.n + 10)

def f(a: S, b: S):
    print("f", a.n, b.n)

def g():
    var x = S(5)
    return f(S(1), h(S(2)))

def main():
    g()
    print("done")
