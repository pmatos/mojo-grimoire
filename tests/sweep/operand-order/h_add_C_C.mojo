def bump(mut k: Int) -> Int:
    k += 1
    print("bump", k)
    return k


struct R(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut k: Int) -> Int:
        k += 1
        print("get", k)
        return k

    def __setitem__(mut self, mut k: Int, v: Int):
        self.a = v


def idr(ref x: Int) -> ref[x] Int:
    return x


def main():
    var k = 1
    var r = R()
    var n = 7
    n[bump(k)] += bump(k)
    print(n)
    print("k", k)
