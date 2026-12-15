struct Q(Movable):
    var v: Int
    def __init__(out self):
        self.v = 0
    def __getitem__(self, i: Int) -> List[List[Int]]:
        return [[1]]
    def __setitem__(mut self, i: Int, v: List[List[Int]]):
        self.v = 1

def f(q: Q, xs: List[Int]):
    q[0] = [xs]

def main():
    f(Q(), List[Int]())
