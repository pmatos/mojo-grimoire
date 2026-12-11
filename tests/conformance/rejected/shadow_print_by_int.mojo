@fieldwise_init
struct C(Copyable):
    var k: Int
    def __call__(self) -> Int:
        return self.k

def main():
    var print = C(1)
    if True:
        var print = 5
        print(3)
