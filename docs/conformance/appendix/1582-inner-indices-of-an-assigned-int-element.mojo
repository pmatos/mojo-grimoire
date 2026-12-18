struct Z(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut k: Int) -> Int:
        k += 1
        print("zget", k)
        return 0

    def __setitem__(mut self, mut k: Int, v: Int):
        self.a = v


def bump(mut k: Int) -> Int:
    k += 1
    print("bump", k)
    return k * 100


def main():
    var k = 1
    var n = 7
    var z = Z()         # its getter adds 1 to k, prints it and gives 0
    n[z[k]][0] = bump(k)    # bump adds 1 to k, prints it, gives k * 100
    print(n)
