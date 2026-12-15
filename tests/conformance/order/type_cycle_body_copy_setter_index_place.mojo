def g(mut q: Q, x: S):
    q[x] = True

struct Q(Movable):
    var s: S
    def __getitem__(self, var i: S) -> Int:
        return 1
    def __setitem__(mut self, var i: S, v: Int):
        pass

struct S(ImplicitlyCopyable):
    var f0: Array[S, 2]

def main():
    print(1)
