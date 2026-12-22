def apv[F: def()](var f: F):
    print("apv")
    f()
    print("vpa")


def apc[F: def() & Copyable](f: F):
    print("apc")
    var g = f.copy()
    g()
    print("cpa")


def main():
    def f():
        print(1)
    apc(f)
    apv(f)
