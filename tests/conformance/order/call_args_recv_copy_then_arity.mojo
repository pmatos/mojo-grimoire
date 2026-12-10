@fieldwise_init
struct C(Copyable):
    var k: Int

    def eat(var self, a: Int) -> Int:
        return a

def main():
    var c = C(1)
    print(c.eat(1, 2))
