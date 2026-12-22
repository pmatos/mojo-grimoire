struct CI(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    @implicit
    def __init__(out self, *, copy: Self):
        print("copy")
        self.n = copy.n


def main():
    var a = CI(1)
    var b = a
    print(b.n)
