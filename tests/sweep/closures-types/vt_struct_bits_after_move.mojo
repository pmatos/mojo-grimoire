def apv[F: def()](var f: F):
    print("apv")
    f()
    print("vpa")


@fieldwise_init
struct Bits(ImplicitlyCopyable):
    var n: Int


def main():
    var p = Bits(1)
    def f() {var p}:
        print(p.n)
    apv(f^)
    f()
