@fieldwise_init
struct T(Copyable):
    var n: Int
    def __call__(self) -> Bool:
        return self.n > 0

@fieldwise_init
struct S(Movable):
    var t: T

def main():
    var s = S(T(4))
    if s.t():
        print("yes")
    print(not s.t())
