@fieldwise_init
struct S(Copyable):
    var x: Int
    def __deinit__(deinit self):
        print("del", self.x)

def bump(mut s: S) -> S:
    s.x += 1
    return S(s.x + 100)

def main():
    var s = S(1)
    var g = bump
    s = g(s)
    print(s.x)
