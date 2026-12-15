@fieldwise_init
struct P(Copyable):
    var x: Int

struct Q(Movable):
    var v: Int
    def __init__(out self):
        self.v = 0
    def __getitem__(self, i: Int) -> Array[Int, 2]:
        return [1, 2]
    def __setitem__(mut self, i: Int, v: List[Int]):
        self.v = i

def main():
    var q = Q()
    q[1] = [1]
    print(q.v)
