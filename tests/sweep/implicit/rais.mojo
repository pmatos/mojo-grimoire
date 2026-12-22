def e(n: Int) -> Int:
    print("e", n)
    return n


struct RR(ImplicitlyCopyable):
    var n: Int

    @implicit
    def __init__(out self, n: Int) raises:
        if n < 0:
            raise "neg"
        self.n = n


def main():
    try:
        var c: RR = 1
        print(c.n)
        var d: RR = -1
        print(d.n)
    except e:
        print("caught", e)
