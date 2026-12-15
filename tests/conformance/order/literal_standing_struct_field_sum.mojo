@fieldwise_init
struct S(Movable):
    var v: Int
    var w: Int

def main():
    var s = S(1, 2)
    var q: List[List[Int]] = [[s.v], [s.w + 1]]
    print(q)
