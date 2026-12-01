@fieldwise_init
struct T(Movable):
    var n: Int
    def __call__(var self, k: Int) -> Int:
        return self.n + k
    def __deinit__(deinit self):
        print("del T", self.n)

@fieldwise_init
struct S(Movable):
    var t: T

def main():
    var s = S(T(4))
    print(s.t(3))
    print("end")
