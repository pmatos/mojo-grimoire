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


def inc(mut n: Int):
    n += 1
    print("inc", n)


def main():
    var a = lambda (x: Int) -> Int: x + 1
    var b = lambda (x: Int, y: Int) -> Int: x * y
    var c = lambda (var x: T) -> Int: x.n
    var d = lambda (mut x: Int): inc(x)
    var i = 1
    d(i)
    print(a(1), b(2, 3), c(T(5)), i)
