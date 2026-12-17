def bump(mut k: Int) -> Int:
    k += 1
    print("bump", k)
    return k * 100


def idr(ref x: Int) -> ref[x] Int:
    return x


def main():
    var k = 1
    print(idr(k) + bump(k))
    print("k", k)
