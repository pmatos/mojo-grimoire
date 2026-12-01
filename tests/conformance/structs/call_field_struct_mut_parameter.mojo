@fieldwise_init
struct T(Movable):
    var n: Int
    def __call__(mut self, k: Int):
        self.n += k

@fieldwise_init
struct S(Movable):
    var t: T

def g(mut s: S):
    s.t(3)

def main():
    var s = S(T(4))
    g(s)
    print(s.t.n)
