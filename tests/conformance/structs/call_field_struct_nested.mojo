@fieldwise_init
struct T(Movable):
    var n: Int
    def __call__(self, k: Int) -> Int:
        return self.n + k

@fieldwise_init
struct A(Movable):
    var t: T

@fieldwise_init
struct S(Movable):
    var a: A

def main():
    var s = S(A(T(4)))
    print(s.a.t(3))
