@fieldwise_init
struct S(Copyable):
    var n: Int
    def m(self) raises -> Int:
        return self.n

def main():
    var a = S(2)
    print(S.m(a))
