struct K(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __init__(out self, *, copy: Self):
        self.n = copy.n + 10
        print("copy", copy.n)

    def __deinit__(deinit self):
        print("del", self.n)


def f() -> Int:
    var l: List[K] = [K(1), K(2), K(3)]
    for i in l:
        try:
            if i.n == 2:
                return i.n
        finally:
            print("read", i.n)
    return 9


def main():
    print("got", f())
    print("end")
