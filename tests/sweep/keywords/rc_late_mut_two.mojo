struct R:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, k: Int) -> Int:
        print("get", self.n, k)
        return self.n * 10 + k

    def __setitem__(mut self, k: Int, v: Int):
        print("set", self.n, k, v)


def f(mut a: Int, mut b: Int):
    print("call", a, b)
    a += 1
    b += 1


def main():
    var r = R(5)
    var s = R(6)
    f(b=r[1], a=s[2])
