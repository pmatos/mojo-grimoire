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


def main():
    var x = T(1)

    def f() {imm x}:
        print("n", x.n)

    for _ in range(2):
        print("round")
        _ = f^
    print("end")
