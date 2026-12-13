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

    def gv(var self, k: Int) -> Int:
        print("gv", self.n, k)
        return self.n + k


def main():
    var x = W(1)
    var y = W(7)
    print(y.gv(x[0]))
