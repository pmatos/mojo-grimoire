struct Q(Movable):
    var v: Int
    def __init__(out self):
        self.v = 0
    def __getitem__(self, i: Int) -> Int:
        return 1
    def __setitem__(mut self, i: Int, v: Bool):
        self.v = 1

def f(q: Q):
    q[0] = [1]

def main():
    f(Q())
