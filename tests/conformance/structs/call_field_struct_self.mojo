@fieldwise_init
struct T(Movable):
    var n: Int
    def __call__(self, k: Int) -> Int:
        return self.n + k

@fieldwise_init
struct S(Movable):
    var t: T
    def go(self) -> Int:
        return self.t(10)

def main():
    var s = S(T(4))
    print(s.go())
