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
    var z = Z()
    var s = String(n[z[k]], bump(k))
    print(s)
    print(String(n[z[k]]) + String(bump(k)))
    var t = String(bump(k), n[z[k]])
    print(t)
    print("k", k)
