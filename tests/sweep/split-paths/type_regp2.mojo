@fieldwise_init
struct Q(RegisterPassable, ImplicitlyCopyable):
    var n: Int
struct T(ImplicitlyCopyable, Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __init__(out self, *, copy: Self):
        self.n = copy.n
    def __deinit__(deinit self):
        print("~T", self.n)
@fieldwise_init
struct S0(Copyable, Movable):
    var a: T
    var c: Q
@fieldwise_init
struct S1(Copyable, Movable):
    var p: S0
    var d: T
def g(b: Bool) raises:
    if b:
        raise Error("e")
def h(b: Bool) raises:
    var u = S1(S0(T(1), Q(1)), T(3))
    if b:
        u.p = S0(T(5), Q(1))
    u.p.c = Q(1)
    print("end")
def main():
    for b in [False, True]:
        try:
            h(b)
        except e:
            print("main", e)
