@fieldwise_init
struct T(Movable):
    var n: Int
    def __call__(self) -> Int:
        return self.n + 1

@fieldwise_init
struct S(Movable):
    var copy: T

def main():
    var s = S(T(1))
    print(s.copy())
