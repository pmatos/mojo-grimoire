@fieldwise_init
struct P(Copyable):
    var x: Int

struct Q(Movable):
    var v: Int
    def __init__(out self):
        self.v = 0
    def __getitem__(self, i: Int) -> List[Int]:
        return [1]
    def __setitem__(mut self, i: Int, v: P):
        self.v = i

def main():
    var q = Q()
    q[1] = [True, zz]
    print(q.v)
