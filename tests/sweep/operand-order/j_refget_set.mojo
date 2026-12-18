struct D(Movable):
    var a: Int

    def __init__(out self):
        self.a = 10

    def __getitem__(ref self, k: Int) -> ref [self] Int:
        print("get", k)
        return self.a

    def __setitem__(mut self, k: Int, v: Int):
        print("set", k, v)
        self.a = v


def idx() -> Int:
    print("idx")
    return 0


def val() -> Int:
    print("val")
    return 5


def main():
    var d = D()
    d[idx()] += val()
    print(d.a)
    d[idx()] = val()
    print(d.a)
