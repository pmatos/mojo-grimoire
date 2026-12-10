@fieldwise_init
struct P(Movable):
    var ys: List[Int]

def main():
    var ls: List[List[Int]] = [[1], [2]]
    var p = P([2])
    print(ls.count(p.ys^), len(p.ys))
