struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def done(deinit self, a: Int):
        print("done", self.n, a)


def main():
    var s = S(n=1)
    s^.done(a=2)
