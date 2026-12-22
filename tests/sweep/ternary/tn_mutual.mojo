struct A(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    @implicit
    def __init__(out self, b: B):
        self.n = b.n


struct B(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    @implicit
    def __init__(out self, a: A):
        self.n = a.n


def main():
    var c = False
    var x = A(1) if c else B(2)
    print(x.n)
