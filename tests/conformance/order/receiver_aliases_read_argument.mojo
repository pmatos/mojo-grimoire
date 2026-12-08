@fieldwise_init
struct C(Copyable):
    var x: Int
    def consume(var self, k: C) -> Int:
        return self.x + k.x
def main():
    var c = C(1)
    print(c^.consume(c))
