@fieldwise_init
struct B(ImplicitlyCopyable):
    var n: Int


@fieldwise_init
struct A(ImplicitlyCopyable):
    var n: Int

    def __add__(self, mut b: B) -> Int:
        print("add")
        b.n += 1
        return self.n + b.n


struct W(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, i: Int) -> B:
        print("get")
        return B(self.n)

    def __setitem__(mut self, i: Int, v: B):
        print("set", v.n)
        self.n = v.n


def main():
    var w = W(1)
    var a = A(5)
    print(a + w[0])
    print(w.n)
