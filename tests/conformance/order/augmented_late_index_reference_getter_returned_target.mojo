@fieldwise_init
struct G(Movable):
    var n: Int

    def __getitem__(ref self, i: Int) -> ref [self] Int:
        print("get")
        return self.n

def num(ref k: Int) -> ref [k] Int:
    return k

def main():
    var g = G(0)
    var k = 7
    num(k)[g[0]] += 1
    print(k)
