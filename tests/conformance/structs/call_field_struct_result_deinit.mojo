@fieldwise_init
struct R(Movable):
    var v: Int
    def __deinit__(deinit self):
        print("del R", self.v)

@fieldwise_init
struct T(Movable):
    var n: Int
    def __call__(self, k: Int) -> R:
        return R(self.n + k)

@fieldwise_init
struct S(Movable):
    var t: T

def main():
    var s = S(T(4))
    s.t(1)
    print("mid")
    var r = s.t(2)
    print(r.v)
