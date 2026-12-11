@fieldwise_init
struct S(Copyable):
    var v: Int
    def g(self, x: Int) raises -> Int:
        return x
    def g(self, x: Bool) -> Int:
        return self.v

def main():
    var s = S(3)
    print(s.g(True))
