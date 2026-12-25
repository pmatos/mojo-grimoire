struct T(ImplicitlyCopyable, Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __init__(out self, *, copy: Self):
        self.n = copy.n
    def __deinit__(deinit self):
        print("~T", self.n)
@fieldwise_init
struct S0(ImplicitlyCopyable, Movable):
    var a: T
    var c: T
@fieldwise_init
struct S1(ImplicitlyCopyable, Movable):
    var p: S0
    var d: T
def g(b: Bool) raises:
    if b:
        raise Error("e")
def g2(b: Bool) raises -> Bool:
    g(b)
    return not b
def g3(b: Bool) raises -> T:
    g(b)
    return T(7)
def h(b: Bool, mut u: S1) raises:
    u.p.c = T(4)
    try:
        g(b)
        if u.p.c.n > 2:
            print(1)
    finally:
        u.p = S0(T(5), T(6))
    print("end")
def main():
    for b in [False, True]:
        try:
            var u = S1(S0(T(1), T(2)), T(3))
            h(b, u)
        except e:
            print("main", e)
