@fieldwise_init
struct A(ImplicitlyCopyable):
    var n: Int

    def __add__(mut self, b: Int) -> Int:
        print("add")
        self.n += 1
        return self.n + b


struct W(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, i: Int) -> A:
        print("get")
        return A(self.n)

    def __setitem__(mut self, i: Int, v: A):
        print("set", v.n)
        self.n = v.n


def main():
    var w = W(1)
    print(w[0] + 2)
    print(w.n)
