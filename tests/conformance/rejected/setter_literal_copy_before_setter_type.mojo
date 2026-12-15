struct Q(Movable):
    var v: Int
    def __init__(out self):
        self.v = 0
    def __getitem__(self, i: Int) -> List[List[Int]]:
        return [[1]]
    def __setitem__(mut self, i: Int, v: List[Int]):
        self.v = 1

def main():
    var q = Q()
    var xs = List[Int]()
    q[0] = [xs]
