struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("init", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def same(ref a: T) -> ref [a] T:
    print("same", a.n)
    return a


def main():
    var a = T(1)
    a = same(a)
    print("a", a.n)
