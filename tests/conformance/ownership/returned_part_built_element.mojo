@fieldwise_init
struct W(Copyable, Movable):
    var x: List[List[Int]]
    var y: List[Int]
def f(mut a: W) -> ref [a] List[List[Int]]:
    return a.x
def build(b: List[Int]) -> List[Int]:
    return [len(b)]
def buildw(b: W) -> List[Int]:
    return [len(b.y)]
def buildl(b: List[List[Int]]) -> List[Int]:
    return [len(b)]
def main():
    var w = W([[1], [2]], [3])
    ref l = f(w)
    l[0] = build(l[1])
    print(len(l[0]))
