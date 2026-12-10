struct S(Movable):
    var v: Int

    def m(self, x: Array[Pair, 1]):
        var b: Bool = 5
        print(b)

def h():
    var b: Bool = 6
    print(b)

struct Pair(Movable):
    var halves: Array[Pair, 2]

def main():
    print(1)
