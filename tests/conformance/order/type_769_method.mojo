struct S(Movable):
    var v: Int

    def m(self, x: Array[Pair, 2]):
        pass

def h():
    var b: Bool = 6
    print(b)

struct Pair(Movable):
    var halves: Array[Pair, 2]

def main():
    print(1)
