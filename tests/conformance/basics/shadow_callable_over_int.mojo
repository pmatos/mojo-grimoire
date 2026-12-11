@fieldwise_init
struct C(Copyable):
    var k: Int
    def __call__(self) -> Int:
        return self.k

def main():
    var f = 2
    if True:
        var f = C(7)
        print("in", f())
    print("out", f)
