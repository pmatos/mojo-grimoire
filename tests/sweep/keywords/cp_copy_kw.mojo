struct S(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy")
        self.n = copy.n


def main():
    var s = S(1)
    var t = S(copy=s)
    print(t.n, s.n)
