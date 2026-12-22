struct RR(ImplicitlyCopyable):
    var n: Int

    @implicit
    def __init__(out self, n: Int) raises:
        if n < 0:
            raise "neg"
        self.n = n


def main():
    var c: RR = 1
    print(c.n)
