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


def e(n: Int) -> Int:
    print("e", n)
    return n


def use(t: T):
    print("use", t.n)


def main():
    var x = T(1)
    for i in range(3):
        def f() raises {imm}:
            if i == 1:
                raise Error("one")
            print(i, x.n)
        try:
            f()
        except e:
            print(e)
