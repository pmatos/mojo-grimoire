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


def ap[T: Movable, //, F: def(var T) -> T](var x: T, f: F) -> T:
    return f(x^)


def main():
    var y = 3
    def g(var a: Int) {imm} -> Int:
        return a + y
    print(ap(4, g))
