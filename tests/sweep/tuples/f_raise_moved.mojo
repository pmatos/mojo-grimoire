struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def bump(mut self):
        self.n += 10


def fail(n: Int) raises -> Int:
    print("fail", n)
    raise Error("no")


def main():
    var x = M(1)
    try:
        var t = (x^, fail(2))
        print(t[0].n)
    except e:
        print("caught", e)
    print("e")
