@fieldwise_init
struct P(Movable):
    var xs: List[Int]


def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def main():
    var p = P([1, 2])
    ref r = f(p.xs^)
    p.xs = [3]
    print(len(r))
