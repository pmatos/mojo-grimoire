def same[F: def() & Copyable](f: F, g: F):
    f()
    g()


def main():
    var x = 1
    def f() {imm x}:
        print(x)
    def g() {imm x}:
        print(x)
    same(f, f)
    same(f, g)
