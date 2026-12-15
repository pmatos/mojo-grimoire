@fieldwise_init
struct S(Copyable):
    var n: Int
    def __neg__(self) raises -> Int:
        return self.n

def main():
    var a = S(2)
    print(-a)
