@fieldwise_init
struct C(Copyable):
    var k: Int
    def __call__(self) -> Int:
        return self.k

def main():
    var f = C(1)
    if True:
        var f = 2
        print("in", f())
    print("out", f())
