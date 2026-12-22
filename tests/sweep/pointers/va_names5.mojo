from std.memory import OwnedPointer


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
    var x = 1
    var a: OwnedPointer[Int] = OwnedPointer(x)
    print(a[])
