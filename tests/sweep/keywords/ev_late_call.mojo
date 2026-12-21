struct R:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, k: Int) -> Int:
        print("get", self.n, k)
        return self.n * 10 + k

    def __setitem__(mut self, k: Int, v: Int):
        print("set", self.n, k, v)


def e(n: Int) -> Int:
    print("e", n)
    return n


def f(a: Int, b: Int, c: Int):
    print("call", a, b, c)


def main():
    var r = R(5)
    f(c=r[3], a=e(1), b=r[e(2)])
