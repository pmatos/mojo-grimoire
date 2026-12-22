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


struct Q:
    var k: Int
    def __init__(out self):
        self.k = 0
    def m(self, var x: T, var y: T):
        print("m", x.n, y.n)

def main():
    var a: List[T] = [T(1), T(2)]
    var b: List[T] = [T(3), T(4)]
    var q = Q()
    q.m(a[0], b[0])
    print("end")
