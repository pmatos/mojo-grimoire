@fieldwise_init
struct S(def() -> None):
    var n: Int
    def __call__(self):
        print("S", self.n)


def ap[F: def()](f: F):
    f()


def main():
    ap(S(3))
