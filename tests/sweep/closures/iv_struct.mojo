@fieldwise_init
struct S[F: def() & Movable]:
    var f: Self.F


def main():
    var xs = List[Int](length=2, fill=3)
    def f() {mut xs}:
        xs.append(1)
    var s = S(f^)
    ref x = xs[0]
    s.f()
    print(x)
