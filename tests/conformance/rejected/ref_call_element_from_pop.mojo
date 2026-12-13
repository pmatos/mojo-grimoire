# An element of a call is assigned from a `pop` of the same list (#83).
@fieldwise_init
struct P(Movable):
    var l: List[Int]


def same(ref p: P) -> ref[p] P:
    return p


def main():
    var p = P([4, 5])
    same(p).l[0] = same(p).l.pop()
    print(p.l[0])
