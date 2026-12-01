@fieldwise_init
struct T(Copyable):
    var n: Int
    def __call__(self, k: Int) -> Int:
        return self.n + k

@fieldwise_init
struct S(Copyable):
    var t: T

def main():
    var xs = [S(T(4)), S(T(5))]
    print(xs[1].t(3))
