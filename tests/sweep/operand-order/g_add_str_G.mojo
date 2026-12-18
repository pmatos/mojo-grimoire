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


struct S(Movable):
    var a: String

    def __init__(out self):
        self.a = "x"

    def __getitem__(self, i: Int) -> String:
        print("sget", i)
        return self.a

    def __setitem__(mut self, i: Int, v: String):
        print("sset", i, v)
        self.a = v


def name(mut k: Int) -> String:
    k += 1
    print("name", k)
    return "y"


def main():
    var k = 1
    var r = R()
    var s = S()
    s[r[k]] += name(k)
    s[r[k]] += String(r[k])
    print(s.a)
    print("k", k)
