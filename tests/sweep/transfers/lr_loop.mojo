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

    def f(var self, k: Int) -> Int:
        print("f", self.n)
        return k

    def g(var self, d: T) -> T:
        print("g", self.n, d.n)
        return self^

    def h(var self, var d: T):
        print("h", self.n, d.n)


def main():
    var x = T(1)
    for i in range(2):
        print(x.f(i))
    print("end")
