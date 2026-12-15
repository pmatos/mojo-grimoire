@fieldwise_init
struct P(Copyable):
    var x: Int

struct Q(Movable):
    var v: Int
    def __init__(out self):
        self.v = 0
    def __getitem__(self, i: Int) -> Bool:
        return True
    def __setitem__(mut self, i: Int, v: Bool):
        self.v = i

def main():
    var q = Q()
    q[1] = [True]
    print(q.v)
