def bump(mut k: Int) -> Int:
    k += 1
    print("bump", k)
    return k * 100


def show(a: List[Int], b: Int):
    print(a, b)


def main():
    var k = 1
    show([k, 0], bump(k))
    print("k", k)
