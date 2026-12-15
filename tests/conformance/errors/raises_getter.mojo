@fieldwise_init
struct S(Copyable):
    var n: Int
    def __getitem__(self, i: Int) raises -> Int:
        return self.n

def main():
    var a = S(2)
    print(a[2])
