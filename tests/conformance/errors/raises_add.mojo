@fieldwise_init
struct S(Copyable):
    var n: Int
    def __add__(self, other: Self) raises -> Int:
        return self.n

def main():
    var a = S(2)
    print(a + a)
