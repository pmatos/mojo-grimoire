struct W(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, i: Int) -> Int:
        print("get", self.n, i)
        return self.n + i

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v

    def __deinit__(deinit self):
        print("del W", self.n)


def gv(var w: W, var z: W, var y: W, k: Int) -> Int:
    print("gv", w.n, k, z.n, y.n)
    return w.n + k


def main():
    var x = W(1)
    var y = W(7)
    var z = W(8)
    print(gv(y, z, y, x[0]))
