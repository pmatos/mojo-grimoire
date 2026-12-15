@fieldwise_init
struct S(Copyable):
    var n: Int
    def __getitem__(self, i: Int) -> Int:
        return self.n
    def __setitem__(mut self, i: Int, v: Int) raises:
        self.n = i

def main():
    var a = S(2)
    a[0] = 5
