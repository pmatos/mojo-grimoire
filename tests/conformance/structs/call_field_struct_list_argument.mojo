@fieldwise_init
struct T(Copyable):
    var n: Int
    def __call__(self, xs: List[Int]) -> Int:
        return self.n + len(xs)

@fieldwise_init
struct S(Movable):
    var t: T

def main():
    var s = S(T(4))
    print(s.t([1, 2, 3]))
