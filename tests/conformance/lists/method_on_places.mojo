@fieldwise_init
struct P(Movable):
    var xs: List[Int]

def grow(mut xs: List[Int]):
    xs.insert(0, 9)
    xs.reverse()

def main():
    var p = P([1, 2])
    p.xs.insert(1, 5)
    print(p.xs.__len__(), p.xs.__getitem__(1), p.xs.count(5))
    var ls: List[List[Int]] = [[1], [2]]
    ls[0].insert(0, ls[1][0])
    ls[1].clear()
    print(len(ls[0]), ls[0][0], len(ls[1]))
    grow(p.xs)
    print(p.xs[0], p.xs[3])
