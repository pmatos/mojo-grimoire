def g(mut q: Q, x: S):
    q[[[x]]] = True

struct Q(Movable):
    var n: Int
    def __getitem__(self, i: List[List[S]]) -> Int:
        return 1
    def __setitem__(mut self, i: List[List[S]], v: Int):
        pass

struct S(ImplicitlyCopyable):
    var f0: Array[S, 2]

def main():
    print(1)
