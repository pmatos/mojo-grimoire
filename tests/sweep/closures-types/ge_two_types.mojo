def two[F: def(), G: def()](f: F, g: G):
    f()
    g()


def main():
    var x = 1
    var y = 2
    def f() {imm x}:
        print(x)
    def g() {imm y}:
        print(y)
    two(f, g)
    two(g, f)
