struct R(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut k: Int) -> Int:
        k += 1
        print("get", k)
        return k * 10

    def __setitem__(mut self, mut k: Int, v: Int):
        self.a = v


def show(a: Int, b: List[Int]):
    print(a, b)


def main():
    var k = 1
    var r = R()
    show(r[k], [k, 0])
    print("k", k)
