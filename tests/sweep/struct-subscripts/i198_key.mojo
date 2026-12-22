@fieldwise_init
struct Key(Movable):
    var v: Int


@fieldwise_init
struct C(Movable):
    var k: Int

    def __getitem__(self, k: Key) -> Int:
        return self.k + k.v

    def __setitem__(mut self, k: Key, v: Int):
        self.k = v


def main():
    var c = C(1)
    var k = Key(2)
    c[k] += 5
    print(c.k)
