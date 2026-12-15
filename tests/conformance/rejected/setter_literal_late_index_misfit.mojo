struct C(Copyable):
    var v: Int
    def __init__(out self):
        self.v = 5

struct Q(Movable):
    var v: Int
    def __init__(out self):
        self.v = 0
    def __getitem__(self, i: List[Int]) -> Int:
        return 1
    def __setitem__(mut self, i: List[Int], v: Int):
        self.v = 1

struct L(Movable):
    var v: Int
    def __init__(out self):
        self.v = 0
    def __getitem__(self, i: Int) -> List[Int]:
        return [1]
    def __setitem__(mut self, i: Int, v: List[Int]):
        self.v = 1

def main():
    var q = Q()
    var l = L()
    var c = C()
    l[0] = [q[[c]]]
