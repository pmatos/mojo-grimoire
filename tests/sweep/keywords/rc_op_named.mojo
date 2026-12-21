struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __add__(self, rhs: Int) -> Int:
        return self.n + rhs

    def __call__(self, a: Int, b: Int):
        print("call", a, b)


def main():
    var s = S(1)
    print(s.__add__(rhs=3))
    s(b=1, a=2)
