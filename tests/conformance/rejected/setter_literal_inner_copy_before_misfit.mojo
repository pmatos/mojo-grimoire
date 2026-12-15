struct C(Copyable):
    var v: Int
    def __init__(out self):
        self.v = 5

struct Q(Movable):
    var v: Int
    def __init__(out self):
        self.v = 0
    def __getitem__(self, i: Int) -> List[List[C]]:
        return [[C()]]
    def __setitem__(mut self, i: Int, v: List[List[C]]):
        self.v = 1

def main():
    var q = Q()
    var c = C()
    q[0] = [[c], True]
