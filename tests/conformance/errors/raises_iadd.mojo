@fieldwise_init
struct S(Copyable):
    var n: Int
    def __iadd__(mut self, i: Int) raises:
        self.n = i

def main():
    var a = S(2)
    a += 4
