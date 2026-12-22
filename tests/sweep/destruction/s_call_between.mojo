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


def mk(n: Int) -> T:
    print("mk")
    return T(n)

def f(var x: T, var y: T, var z: T):
    print("f", x.n, y.n)

def main():
    var a: List[T] = [T(1), T(2)]
    var b: List[T] = [T(3), T(4)]
    f(a[0], mk(7), b[0])
    print("end")
