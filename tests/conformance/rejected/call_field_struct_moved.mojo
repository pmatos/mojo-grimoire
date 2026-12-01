@fieldwise_init
struct T(Movable):
    var n: Int
    def __call__(self, k: Int) -> Int:
        return self.n + k

@fieldwise_init
struct S(Movable):
    var t: T

def take(var t: T):
    pass

def main():
    var s = S(T(4))
    take(s.t^)
    print(s.t(1))
