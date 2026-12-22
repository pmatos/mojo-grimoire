struct C(ImplicitlyCopyable):
    var n: Int

    @implicit
    def __init__(out self, n: Int):
        print("conv", n)
        self.n = n


def main():
    var c = False
    var x = C(1) if c else 7
    print(x.n)
    var y = 7 if c else C(1)
    print(y.n)
