@fieldwise_init
struct C(Movable):
    var k: Int
    def __call__(ref self) -> ref [self] C:
        return self

@fieldwise_init
struct S(Movable):
    var f: C

def main():
    var s = S(C(1))
    ref r = s.f()
    s.f = C(4)
    print(r.k)
