struct S(Movable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v
        if v > 0:
            var v = 7
            print("init-in", v)
        print("init-out", v)


def main():
    var s = S(3)
    print(s.v)
