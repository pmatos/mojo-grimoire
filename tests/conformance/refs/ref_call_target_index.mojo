@fieldwise_init
struct P(Movable):
    var a: Int


def change(mut i: Int, ref p: P) -> ref[p] P:
    i += 1
    return p


def main():
    var a: List[Int] = [0, 0, 0]
    var p = P(1)
    var i = 0
    a[i] = change(i, p).a
    print(a, i)
