@fieldwise_init
struct P(Movable):
    var a: Int


def same(ref p: P) -> ref[p] P:
    print("same")
    return p


def main():
    var p = P(0)
    var n = 5
    n[same(p).a] += 1
    print(n)
    same(p).a[0] += 1
    print(p.a)
