struct R(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, i: Int) -> List[Int]:
        print("get", i)
        return [i, i + 1]

    def __setitem__(mut self, i: Int, v: List[Int]):
        print("set", i, v)

def main():
    var r = R(0)
    print(r[3][1:])
    var a = r[5][0:]
    print(a[0])
