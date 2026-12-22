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


def f(var x: T, y: List[T]):
    print("f", x.n, y[0].n)

def g(y: List[T], var x: T):
    print("f", x.n, y[0].n)

def h(var y: List[T], var x: T):
    print("f", x.n, y[0].n)

def k(var x: T, var y: List[T]):
    print("f", x.n, y[0].n)

def main():
    var a: List[T] = [T(1), T(2)]
    var b: List[T] = [T(3), T(4)]
    var c: List[T] = [T(5), T(6)]
    var t = T(9)
    var z: List[List[T]] = [[a[0], b[0]], [c[0], a[1]]]
    print("end")
