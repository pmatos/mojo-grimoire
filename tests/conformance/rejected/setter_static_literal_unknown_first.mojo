struct Q(Movable):
    var v: Int
    def __init__(out self):
        self.v = 0
    def __getitem__(self, i: Int) -> List[Int]:
        return [1]
    def __setitem__(mut self, i: Int, v: List[Int]):
        self.v = 1

def main():
    var q = Q()
    Q.__setitem__(q, 0, [True, zz])
