def two[F: def(), G: def()](f: F, g: G):
    f()
    g()


def main():
    def f():
        print("f")
    def g():
        print("g")
    two(f, g)
