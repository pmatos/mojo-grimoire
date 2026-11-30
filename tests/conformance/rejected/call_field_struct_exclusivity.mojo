@fieldwise_init
struct T(Movable):
    var n: Int
    def __call__(mut self, s: S):
        self.n += 1

@fieldwise_init
struct S(Movable):
    var t: T

def main():
    var s = S(T(4))
    s.t(s)
    print(s.t.n)
