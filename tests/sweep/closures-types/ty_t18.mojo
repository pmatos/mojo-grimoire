def ap[F: def() & Copyable](f: F):
    f()


def main():
    var x = 1
    def g() {mut x}:
        x += 1
    ap(g)
    print(x)
