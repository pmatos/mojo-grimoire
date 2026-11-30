@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int
    def __call__(var self, k: Int) -> Int:
        self.n += 10
        return self.n + k

@fieldwise_init
struct S(Copyable):
    var t: T

def main():
    var s = S(T(4))
    print(s.t(3))
    print(s.t.n)
