def g(mut q: Q, x: S, l: List[Int]):
    q[l[fi(x)]] = True

def fi(var s: S) -> Int:
    return 1

struct Q(Movable):
    var n: Int
    def __getitem__(self, i: Int) -> Int:
        return 1
    def __setitem__(mut self, i: Int, v: Int):
        pass

struct S(ImplicitlyCopyable):
    var f0: Array[S, 2]

def main():
    print(1)
