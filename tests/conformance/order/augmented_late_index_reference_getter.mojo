@fieldwise_init
struct G(Movable):
    var n: Int

    def __getitem__(ref self, i: Int) -> ref [self] Int:
        print("get")
        return self.n

def main():
    var g = G(0)
    var k = 7
    k[g[0]] += 1
    print(k)
