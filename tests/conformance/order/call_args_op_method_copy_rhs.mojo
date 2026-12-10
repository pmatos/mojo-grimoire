@fieldwise_init
struct C(Copyable):
    var k: Int

@fieldwise_init
struct V(Copyable):
    var k: Int

    def __add__(self, var o: C) -> Int:
        return self.k + o.k

def main():
    var v = V(1)
    var c = C(2)
    print(v + c)
