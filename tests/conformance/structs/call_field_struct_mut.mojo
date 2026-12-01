@fieldwise_init
struct T(Movable):
    var n: Int
    def __call__(mut self, k: Int):
        self.n += k

@fieldwise_init
struct S(Movable):
    var t: T

def main():
    var s = S(T(4))
    s.t(3)
    s.t(2)
    print(s.t.n)
