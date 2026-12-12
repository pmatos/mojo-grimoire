@fieldwise_init
struct C(Copyable, Movable):
    var k: Int
    def __call__(self, x: Int) -> Int:
        return self.k + x

def mk() -> C:
    return C(10)

def main():
    var xs: List[C] = [C(1), C(2)]
    print(xs[1](5))
    print(mk()(3))
