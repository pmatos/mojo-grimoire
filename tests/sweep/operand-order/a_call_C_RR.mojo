def bump(mut k: Int) -> Int:
    k += 1
    print("bump", k)
    return k * 100


def idr(ref x: Int) -> ref[x] Int:
    return x


def show(a: Int, b: Int):
    print(a, b)


def main():
    var k = 1
    show(bump(k), idr(k))
    print("k", k)
