struct K(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __init__(out self, *, copy: Self):
        self.n = copy.n + 10
        print("copy", copy.n)

    def __deinit__(deinit self):
        print("del", self.n)


def take(var w: K):
    print("take", w.n)


def f(k: Int) -> Int:
    var a = K(1)
    try:
        if k == 1:
            return 5
        print("on")
    finally:
        print("fin")
        take(a)
        print("fin2")
    print("after", a.n)
    return 6


def main():
    print("got", f(0))
    print("got", f(1))
    print("end")
