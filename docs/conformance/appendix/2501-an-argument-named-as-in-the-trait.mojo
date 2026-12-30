trait T:
    comptime V: Copyable
    def f(mut self, a: Int) raises -> Self.V:
        ...


@fieldwise_init
struct S(T):
    comptime V = Int
    def f(mut self, b: Int) raises -> Int:
        return 7


def g[X: T](mut x: X, mut y: Int) raises -> X.V:
    return x.f(a=y)


def main() raises:
    var s = S()
    var i = 1
    print(g(s, i))
