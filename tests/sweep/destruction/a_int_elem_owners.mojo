struct D(Movable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

    def __del__(deinit self):
        print("del D")


struct W(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __del__(deinit self):
        print("del W")


def main():
    var w = W(3)
    var d = D(0)
    print(w.n[d.v])
