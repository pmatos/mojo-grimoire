@fieldwise_init
struct S(Copyable, Movable):
    var k: Int

    def put(mut self, mut a: Int):
        self.k = 8
        a += 1


def main():
    var k = 7
    var s = S(2)
    s.put(k[0])
    print(k)
