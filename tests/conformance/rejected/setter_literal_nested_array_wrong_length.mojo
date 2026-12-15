def bump(mut x: Int) -> Int:
    x += 1
    return x

def two() -> List[Int]:
    return [1, 2]

struct Q(Movable):
    var v: Int
    def __init__(out self):
        self.v = 0
    def __getitem__(self, i: Int) -> List[Array[Int, 2]]:
        return [[1, 2]]
    def __setitem__(mut self, i: Int, v: List[Array[Int, 2]]):
        self.v = i

def main():
    var q = Q()
    var x = 1
    q[1] = [[1], zz]
    print(q.v, x)
