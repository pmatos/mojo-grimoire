def ap[F: def()](f: F):
    f()


def h():
    print("h")


def main():
    def g():
        print("g")
    ap(g)
    ap(h)
    print("end")
