struct KS(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, var i: String) -> Int:
        print("get", i)
        return self.a

    def __setitem__(mut self, var i: String, v: Int):
        print("set", i, v)
        self.a = v


def key() -> String:
    print("key")
    return "a"


def main():
    var ks = KS()
    var s = String("a")
    ks[s] += 1
    print(ks.a, s)
