def apv[F: def()](var f: F):
    print("apv")
    f()
    print("vpa")


@fieldwise_init
struct Reg(ImplicitlyCopyable, RegisterPassable):
    var n: Int


def main():
    var p = Reg(1)
    def f() {var p}:
        print(p.n)
    apv(f^)
    f()
