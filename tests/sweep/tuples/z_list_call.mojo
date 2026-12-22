struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("del", self.n)

    def bump(mut self):
        self.n += 10


@fieldwise_init
struct P(ImplicitlyCopyable):
    var a: T
    var b: T

@fieldwise_init
struct Q(ImplicitlyCopyable):
    var a: T
    var b: P

def f(var x: T, y: Tuple[T, T]):
    print("f", x.n, y[0].n)

def g(var x: T, y: P):
    print("f", x.n, y.a.n)

def h(x: Tuple[T, T], y: Tuple[T, T]):
    print("f", x[0].n, y[0].n)

def mk(n: Int) -> T:
    return T(n)

def main():
    var a: List[T] = [T(1), T(2)]
    var b: List[T] = [T(3), T(4)]
    var c: List[T] = [T(5), T(6)]
    var t = T(9)
    var z = [(a[0], t), (b[0], mk(7))]
    print("end")
