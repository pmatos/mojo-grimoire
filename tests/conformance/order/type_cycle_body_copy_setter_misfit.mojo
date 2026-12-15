def g(mut c: C):
    c[0] = 1

struct C(Movable):
    var s: S
    def __getitem__(ref self, i: Int) -> ref [self] S:
        return self.s
    def __setitem__(mut self, i: Int, var v: S):
        self.s = v^

struct S(ImplicitlyCopyable):
    var f0: Array[S, 2]

def main():
    print(1)
