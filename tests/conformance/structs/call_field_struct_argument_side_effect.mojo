@fieldwise_init
struct T(Movable):
    var n: Int
    def __call__(self, k: Int) -> Int:
        return self.n + k

@fieldwise_init
struct S(Movable):
    var t: T

def f() -> Int:
    print("f")
    return 2

def main():
    var s = S(T(4))
    print(s.t(f()))
