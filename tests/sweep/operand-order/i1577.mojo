@fieldwise_init
struct G(Movable):
    var n: Int

    def __getitem__(self, i: Int) -> Int:
        print("get")
        return self.n

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v

def main():
    var g = G(0)
    var k = 7
    k[g[0]] += 1
    print(k)
