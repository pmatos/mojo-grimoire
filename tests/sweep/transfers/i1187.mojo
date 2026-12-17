struct S(Movable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v


def f(mut a: S) -> ref [a] S:
    return a


def main():
    var s = S(1)
    f(s)
    print("end")
