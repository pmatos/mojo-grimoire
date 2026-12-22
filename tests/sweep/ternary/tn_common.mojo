struct A(ImplicitlyCopyable):
    var n: Int

    @implicit
    def __init__(out self, n: Int):
        self.n = n


struct B(ImplicitlyCopyable):
    var n: Int

    @implicit
    def __init__(out self, n: Int):
        self.n = n


def main():
    var c = False
    var x = A(1) if c else B(2)
    print(x.n)
