def ap0[F: def()](f: F):
    f()


def main() raises:
    var x = 1
    def f() raises {imm}:
        print(x)
    ap0(f)
