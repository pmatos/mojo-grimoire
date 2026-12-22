def ap[F: def()](f: F):
    f()


def main():
    var xs = List[Int](length=2, fill=3)
    def f() {mut xs}:
        xs.append(1)
    ref x = xs[0]
    ap(f)
    print(x)
