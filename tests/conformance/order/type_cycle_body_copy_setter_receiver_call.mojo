def g(mut qs: List[Q], x: S):
    qs[fi(x)][0] = True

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
