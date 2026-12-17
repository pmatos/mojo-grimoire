def h(var n: N) -> Int:
    return 1

def g(mut q: Q, n: N):
    q[h(n)] = True

@fieldwise_init
struct N(Movable):
    var i: Int

struct Q(Movable):
    var k: Int
    def __getitem__(self, i: Int) -> Int:
        return 1
    def __setitem__(mut self, i: Int, v: Int):
        pass

def main():
    print(1)
